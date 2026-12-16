import H7PetalSlots

/-! Global greedy placement across different flowers. The family of
events may use different opposite terminals and different minimum pairs.
Only the intrinsic center is fixed for a given flower. -/
namespace H7PureGreedy
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskNormalize H7PetalKernel H7TripleBridge H7PetalSlots Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop}
variable {M R U : Region α} {L : List (Region α)} {G : List α}
variable {p a i j : α} {r : Rep α} {E : Served α}

abbrev Event (α : Type u) := Region α × Region α
abbrev FlowerOf (α : Type u) := Event α → Region α
abbrev Center (α : Type u) := Region α → α
abbrev Dispatch (α : Type u) := Event α → Region α
variable {W : FlowerOf α} {c : Center α} {e d : Event α}
variable {I : List (Event α)} {pay : Dispatch α}

def Pure (F : Region α → Prop) (W : FlowerOf α) (c : Center α) (e : Event α) :=
  ∃ p i j, Base F e.2 p (c (W e)) i j ∧ e.1 = pair F p (c (W e)) ∧
    W e = pair F i j ∧ (∀ t, e.1 t → W e t → t = c (W e))

def Dispatches (F : Region α → Prop) (r : Rep α) (W : FlowerOf α)
    (I : List (Event α)) (pay : Dispatch α) :=
  (∀ e ∈ I, Slot F r (W e) (pay e)) ∧
  (∀ e ∈ I, ∀ d ∈ I, W e = W d → pay e = pay d → e = d)

def assigned (W : FlowerOf α) (I : List (Event α)) (pay : Dispatch α)
    (R : Region α) : Served α :=
  fun T A M => (A,M) ∈ I ∧ W (A,M) = R ∧ pay (A,M) = T

theorem target_eq (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (b : Base F M p a i j) : M = step F (pair F i j) p := by
  have closed := (counts f bot).good
  have q := faces closed f.meets cap b.depth b.target b.minimum
  have mi := q.xm.1 _ q.xx
  have mj := q.ym.1 _ q.yy
  have mp := q.xm.1 _ (q.ax.1 _ (H7Exchange.left F p a))
  have low := pair_le b.target mi mj
  have fs := step_closed closed b.target low mp
  have fi := step_incl F (pair F i j) p
  have fa := pair_le fs (added F _ _) (fi _ b.core)
  apply incl_antisymm _ (step_le b.target low mp)
  rw [← b.minimum.1]
  apply (grow_le_iff F fs _ _).mpr
  intro z hz
  rcases hz with t|t
  · exact fa _ t
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl
    · exact fi _ (H7Exchange.left _ _ _)
    · exact fi _ (H7Exchange.right _ _ _)

theorem source_out (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (b : Base F M p a i j) : ¬ pair F i j p := by
  have nd := b.nd
  simp only [List.nodup_cons] at nd
  have ij : i ≠ j := fun e => nd.2.2.1 (by simp [e])
  have r := (counts f bot).pair ij
  intro rp
  have inside := pair_le r rp b.core
  have eq := saturation (pair_cap f bot cap) b.depth ij r inside
  have hi := minimum_outside F (counts f bot).good (depth_closed F b.depth) b.target b.minimum i (by simp)
  exact hi (eq.symm ▸ H7Exchange.left _ _ _)

theorem choose_menu (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (valid : ∀ d ∈ I, Pure F W c d) (fresh : e ∉ I)
    (b : Base F e.2 p (c (W e)) i j) (eqA : e.1 = pair F p (c (W e)))
    (eqR : W e = pair F i j) :
    Menu F p (c (W e)) i j (assigned W I pay (W e)) := by
  have nd := b.nd
  simp only [List.nodup_cons] at nd
  have ai : c (W e) ≠ i := fun v => nd.2.1 (by simp [v])
  have aj : c (W e) ≠ j := fun v => nd.2.1 (by simp [v])
  constructor
  · intro T A M h
    obtain ⟨mem,same,_⟩ := h
    obtain ⟨q,k,l,b',ea,er,sep⟩ := valid _ mem
    rw [same] at b' ea er sep
    have out := source_out f bot cap b'
    have target := target_eq f bot cap b'
    have sameR := eqR.symm.trans er
    rw [← sameR] at out target
    have da : Depth F A 4 := by
      change A = _ at ea
      exact ea.symm ▸ b'.depth
    exact ⟨q,out,ea,target,da,
      fun x => ai (sep i x (eqR.symm ▸ H7Exchange.left F i j)).symm,
      fun x => aj (sep j x (eqR.symm ▸ H7Exchange.right F i j)).symm⟩
  · intro T V A M x y
    exact x.2.2.symm.trans y.2.2
  · intro T h
    have mem := h.1
    rw [← eqA,← target_eq f bot cap b] at mem
    exact fresh mem

def FreshFamily (F : Region α → Prop) (r : Rep α) :=
  ∀ (p a i j : α) (M : Region α) (E : Served α),
    Base F M p a i j → Menu F p a i j E → Vacant F r (pair F i j) E

theorem greedy (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (free : FreshFamily F r) (valid : ∀ e ∈ I, Pure F W c e) (nd : I.Nodup) :
    ∃ pay, Dispatches F r W I pay := by
  induction I with
  | nil => exact ⟨fun _ => zero,by simp [Dispatches]⟩
  | cons e I ih =>
    obtain ⟨fresh,nI⟩ := List.nodup_cons.mp nd
    have tail : ∀ d ∈ I, Pure F W c d := fun d h => valid d (List.mem_cons_of_mem _ h)
    obtain ⟨pay,old,unique⟩ := ih tail nI
    obtain ⟨p,i,j,b,ea,er,_⟩ := valid e (by simp)
    have menu := choose_menu (pay:=pay) f bot cap tail fresh b ea er
    obtain ⟨T,slot,unused⟩ := free p (c (W e)) i j e.2 _ b menu
    rw [← er] at slot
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
      rcases List.mem_cons.mp ma with rfl|u <;> rcases List.mem_cons.mp mb with rfl|v
      · rfl
      · exact False.elim (diff _ v w.symm eq.symm)
      · exact False.elim (diff _ u w eq)
      · rw [same _ u,same _ v] at eq
        exact unique _ u _ v w eq

#print axioms target_eq
#print axioms source_out
#print axioms choose_menu
#print axioms greedy
end
end H7PureGreedy
