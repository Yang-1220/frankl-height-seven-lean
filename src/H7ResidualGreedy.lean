import H7ResidualSeed
import H7MixedLift

/-! Common-center recovery and simultaneous placement for a list of
genuine outflows. No center map and no intersection condition is supplied. -/
namespace H7ResidualGreedy
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7FlowerKernel H7PetalSlots H7ResidualSeed
open H7PureGreedy H7TripleBridge Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A M R T : Region α} {L : List (Region α)} {G : List α}
variable {p a i j : α}
variable {W : FlowerOf α} {e d : Event α} {r : Rep α} {E : Served α}
variable {I : List (Event α)} {pay : Dispatch α} {Mode : α → α → Prop}

def Unique (F : Region α → Prop) :=
  ∀ h r t, r ≠ h → t ≠ h → sing F h r → sing F h t → r=t

def Outflow (F : Region α → Prop) (W : FlowerOf α) (Mode : α → α → Prop) (e : Event α) :=
  ∃ p a i j, Raw F e.1 e.2 (W e) p a i j ∧ Mode i j

def FreshFor (F : Region α → Prop) (r : Rep α) (Mode : α → α → Prop) :=
  ∀ (p a i j : α) (M : Region α) (E : Served α),
    H7Mixed.Raw F M p a i j → Mode i j → Menu F p a i j E → Vacant F r (pair F i j) E

theorem to_mixed (hc : ClosedWhenGood F) (u : Unique F)
    (b : Data F A M R p a i j) : H7Mixed.Raw F M p a i j := by
  have d := b.depth
  have m := b.minimum
  have core := b.hit
  rw [b.source] at d m
  rw [b.row] at core
  exact ⟨b.nd hc,b.other,b.term,u,b.target,d,m,core⟩

theorem to_pure (b : H7Mixed.Raw F M p a i j) (ti : Terminal F i) (tj : Terminal F j) :
    Base F M p a i j :=
  ⟨⟨b.nd,b.tp,b.ta,ti,tj,b.unique⟩,b.target,b.depth,b.minimum,b.core⟩

theorem orient (f : Family F L) (bot : F zero) (stars : Stars F) (h : Outflow F W Mode e) :
    ∃ p a i j, Data F e.1 e.2 (W e) p a i j ∧ Mode i j := by
  obtain ⟨p,a,i,j,b,z⟩ := h
  rcases b.orient f bot stars with b|b
  · exact ⟨_,_,_,_,b,z⟩
  · exact ⟨_,_,_,_,b,z⟩

theorem flower_rank (f : Family F L) (bot : F zero) (stars : Stars F) (h : Outflow F W Mode e) :
    Depth F (W e) 3 ∧ ¬ Depth F (W e) 4 := by
  obtain ⟨_,_,_,_,b,_⟩ := orient f bot stars h
  exact ⟨b.r3 f bot,b.thin⟩

theorem menu_at (f : Family F L) (bot : F zero) (stars : Stars F)
    (valid : ∀ d ∈ I, Outflow F W Mode d) (fresh : e ∉ I)
    (b : Data F e.1 e.2 (W e) p a i j) :
    Menu F p a i j (assigned W I pay (W e)) := by
  have hc := (counts f bot).good
  have nd := b.nd hc
  simp only [List.nodup_cons] at nd
  have ai : a ≠ i := fun v => nd.2.1 (by simp [v])
  have aj : a ≠ j := fun v => nd.2.1 (by simp [v])
  constructor
  · intro T A M h
    obtain ⟨mem,same,_⟩ := h
    obtain ⟨q,c,k,l,b',_⟩ := orient f bot stars (valid _ mem)
    change Data F A M (W (A,M)) q c k l at b'
    rw [same] at b'
    have eq := b.unique f bot (b'.intrinsic hc)
    subst c
    have out := b'.opp hc
    have tar := b'.target_eq hc
    rw [b.row] at out tar
    exact ⟨q,out,b'.source,tar,b'.depth,
      fun x => ai (b'.intersection f bot x b.ri).symm,
      fun x => aj (b'.intersection f bot x b.rj).symm⟩
  · intro T V A M x y
    exact x.2.2.symm.trans y.2.2
  · intro T h
    have mem := h.1
    rw [← b.source,← b.row,← b.target_eq hc] at mem
    exact fresh mem

theorem dispatch (f : Family F L) (stars : Stars F) (bot : F zero) (u : Unique F)
    (free : FreshFor F r Mode) (valid : ∀ e ∈ I, Outflow F W Mode e) (nd : I.Nodup) :
    ∃ pay, Dispatches F r W I pay := by
  induction I with
  | nil => exact ⟨fun _ => zero,by simp [Dispatches]⟩
  | cons e I ih =>
    obtain ⟨fresh,nI⟩ := List.nodup_cons.mp nd
    have tail : ∀ d ∈ I, Outflow F W Mode d := fun d h => valid d (List.mem_cons_of_mem _ h)
    obtain ⟨pay,old,unique⟩ := ih tail nI
    obtain ⟨p,a,i,j,b,md⟩ := orient f bot stars (valid e (by simp))
    have menu := menu_at (pay:=pay) f bot stars tail fresh b
    obtain ⟨T,slot,unused⟩ := free p a i j e.2 _ (to_mixed (counts f bot).good u b) md menu
    rw [← b.row] at slot
    let next : Dispatch α := fun d => if d = e then T else pay d
    have current : next e = T := by simp [next]
    have same (d : Event α) (m : d ∈ I) : next d = pay d := by
      have ne : d ≠ e := fun h => fresh (h ▸ m)
      simp [next,ne]
    have diff (d : Event α) (m : d ∈ I) (w : W d = W e) (x : next d = next e) : False := by
      rw [same _ m,current] at x
      exact unused d.1 d.2 ⟨m,w,x⟩
    refine ⟨next,?_,?_⟩
    · intro d h
      rcases List.mem_cons.mp h with rfl|m
      · rw [current]
        exact slot
      · rw [same _ m]
        exact old _ m
    · intro a ma b mb w eq
      rcases List.mem_cons.mp ma with rfl|v <;> rcases List.mem_cons.mp mb with rfl|z
      · rfl
      · exact False.elim (diff _ z w.symm eq.symm)
      · exact False.elim (diff _ v w eq)
      · rw [same _ v,same _ z] at eq
        exact unique _ v _ z w eq

theorem terminal_dispatch (f : Family F L) (stars : Stars F) (bot : F zero) (u : Unique F)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G) (fixed : Fixed F r)
    (valid : ∀ e ∈ I, Outflow F W (fun i j => Terminal F i ∧ Terminal F j) e) (nd : I.Nodup) :
    ∃ pay, Dispatches F r W I pay := by
  apply dispatch f stars bot u _ valid nd
  intro p a i j M E b md menu
  exact H7PureDispatch.fresh f stars bot cap ng all fixed p a i j M E
    (to_pure b md.1 md.2) menu

#print axioms to_mixed
#print axioms flower_rank
#print axioms menu_at
#print axioms dispatch
#print axioms terminal_dispatch
end
end H7ResidualGreedy
