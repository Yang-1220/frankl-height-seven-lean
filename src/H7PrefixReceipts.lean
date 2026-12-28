import H7Branches

/-! R08. Saturated triple, one-hit case. No exchange axiom is needed.
If every single-off witness contained i then i could be added to the
rank-three base *before* the three strict steps, violating height seven.
Deleting the escaping label yields an actual closed rank-five prefix.
The map that adjoins i recovers the entire original row, giving capacity
one per direction, not one per undirected receipt. -/
namespace H7PrefixReceipts
open FranklGenerators H7Exchange H7RankCap H7Branches Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A S N T R : Region α} {J : List α} {L : List (Region α)}
variable {i j : α} {r : Nat}

/-- General saturation escape lemma. The chosen off-branch is an original
row carrying all the other required labels, but neither x nor i. -/
theorem escape (hc : ClosedWhenGood F) (cap : Cap F 6) (sat : r + J.length = 6)
    (d : Depth F A r) (ft : F T) (at' : Incl A T)
    (nd : J.Nodup) (on : ∀ x ∈ J, T x) (off : OffRows F A J)
    (ti : T i) (ai : ¬ A i) :
    ∃ x ∈ J, ∃ N, F N ∧ Incl A N ∧ ¬ N x ∧
      (∀ y ∈ J, y ≠ x → N y) ∧ ¬ N i := by
  apply Classical.byContradiction
  intro bad
  have growOff : OffRows F (step F A i) J := by
    intro x hx
    obtain ⟨M,fm,am,mx,other⟩ := off x hx
    have mi : M i := Classical.byContradiction fun n => bad ⟨x,hx,M,fm,am,mx,other,n⟩
    exact ⟨M,fm,step_le fm am mi,mx,other⟩
  have e : A ≠ step F A i := fun eq => ai (eq.symm ▸ added F A i)
  have dx := Depth.next d (step_closed hc ft at' ti) ⟨step_incl F A i,e⟩
  have := cap _ _ (depth_grow hc dx ft (step_le ft at' ti) on growOff nd).1
  omega

/-- Exact receipt in the original closure system, including its generator
and its recovery map. No uniqueness of a chosen branch is required. -/
theorem prefix_receipt (hc : ClosedWhenGood F) (cap : Cap F 6)
    (d : Depth F A 3) (ft : F T) (at' : Incl A T)
    (nd : J.Nodup) (three : J.length = 3)
    (on : ∀ x ∈ J, T x) (off : OffRows F A J)
    (ti : T i) (ai : ¬ A i) :
    ∃ x ∈ J, ∃ R, R = grow F A (J.erase x) ∧ Depth F R 5 ∧
      ¬ Depth F R 6 ∧ Proper R T ∧ ¬ R i ∧ step F R i = T := by
  obtain ⟨x,hx,N,fn,an,nx,other,ni⟩ :=
    escape hc cap (by omega) d ft at' nd on off ti ai
  let K := J.erase x
  have klen : 3 + K.length = 5 := by
    unfold K
    rw [List.length_erase_of_mem hx]
    omega
  have sub : ∀ y ∈ K, y ∈ J := fun _ hy => List.mem_of_mem_erase hy
  have kn : ∀ y ∈ K, N y := by
    intro y hy
    exact other y (sub _ hy) (fun e => nd.not_mem_erase (e ▸ hy))
  let U := grow F A K
  have hu := depth_grow hc d ft at' (fun y hy => on y (sub y hy))
    (off.weaken sub) (nd.erase x)
  have un : Incl U N := (depth_grow hc d fn an kn (off.weaken sub) (nd.erase x)).2
  have ui : ¬ U i := fun h => ni (un _ h)
  have ut : Proper U T := ⟨hu.2,fun e => ui (e.symm ▸ ti)⟩
  have d5 : Depth F U 5 := klen ▸ hu.1
  have d6 : ¬ Depth F U 6 := by
    intro h
    have := cap _ _ (Depth.next h ft ut)
    omega
  have eq : step F U i = T :=
    complete (n := 4) cap d5 ft (step_closed hc ft ut.1 ti)
      (step_incl F U i) (step_le ft ut.1 ti) ui (added F U i)
  exact ⟨x,hx,U,rfl,d5,d6,ut,ui,eq⟩

/-- We count actual *rows*, not distinct descriptions of the same row.
The off witnesses may vary with T. The exact line identity is unnecessary:
a proper trace whose closure has depth at least three suffices. -/
def Triple (F : Region α → Prop) (S T : Region α) : Prop :=
  ¬ Incl S T ∧ Depth F (cl F (proj S T)) 3 ∧
  ∃ J : List α, J.Nodup ∧ J.length = 3 ∧ (∀ x ∈ J, T x) ∧ OffRows F (proj S T) J

def single (F : Region α → Prop) (S : Region α) (L : List (Region α)) (i j : α) :=
  L.filter fun T => decide (Triple F S T ∧ T i ∧ ¬ T j)

def slots (F : Region α → Prop) (S : Region α) (L : List (Region α)) (i j : α) :=
  (low L i j).filter fun R => decide (¬ Incl S R ∧ Depth F R 5 ∧ ¬ Depth F R 6)

theorem mem_single : T ∈ single F S L i j ↔ T ∈ L ∧ Triple F S T ∧ T i ∧ ¬ T j := by
  simp [single]

theorem mem_slots : R ∈ slots F S L i j ↔
    (R ∈ L ∧ ¬ R i ∧ ¬ R j) ∧ ¬ Incl S R ∧ Depth F R 5 ∧ ¬ Depth F R 6 := by
  simp only [slots,low,List.mem_filter,decide_eq_true_eq]

theorem pay_single (hc : ClosedWhenGood F) (cap : Cap F 6)
    (exactRows : ∀ D, D ∈ L ↔ F D) (outside : ¬ cl F S i)
    (ht : T ∈ single F S L i j) : ∃ R ∈ slots F S L i j, step F R i = T := by
  obtain ⟨tl,⟨partialT,d,J,nd,three,on,off⟩,ti,tj⟩ := mem_single.mp ht
  have ft := (exactRows _).mp tl
  have inc : Incl (cl F (proj S T)) T :=
    (cl_le_iff F ft).mpr (fun _ h => h.2)
  have ai : ¬ cl F (proj S T) i := by
    intro hit
    exact outside (fun B fb sb => hit B fb (fun x h => sb x h.1))
  obtain ⟨_,_,U,_,d5,d6,ut,ui,eq⟩ := prefix_receipt hc cap d ft inc nd three on off.lift ti ai
  have ul := (exactRows U).mpr (depth_closed F d5)
  have uj : ¬ U j := fun h => tj (ut.1 j h)
  have us : ¬ Incl S U := fun h => partialT (incl_trans h ut.1)
  exact ⟨U,mem_slots.mpr ⟨⟨ul,ui,uj⟩,us,d5,d6⟩,eq⟩

/-- At most one use of a rank-five row for this particular direction. -/
theorem capacity_one (hc : ClosedWhenGood F) (cap : Cap F 6)
    (exactRows : ∀ D, D ∈ L ↔ F D) (nd : L.Nodup) (outside : ¬ cl F S i) :
    (single F S L i j).length ≤ (slots F S L i j).length := by
  apply charge (fun T R => step F R i = T) _ _ _ (nd.sublist List.filter_sublist)
  · exact fun _ ht => pay_single hc cap exactRows outside ht
  · exact fun _ _ _ _ _ hi hj => hi.symm.trans hj

/-- The pair is fixed once. Its full-trace witnesses supply both outside
conditions. Slots avoid both labels, have exact rank five, and do not
have full trace, so old full-trace slots and rank-six slots are excluded. -/
theorem capacity_two (meets : InterClosed F) (cap : Cap F 6)
    (exactRows : ∀ D, D ∈ L ↔ F D) (nd : L.Nodup)
    (full : Branches F S S [i,j]) :
    (single F S L i j).length + (single F S L j i).length ≤
    2 * (slots F S L i j).length := by
  have hc := closed_of_finite_meets F meets L (fun D => (exactRows D).mpr)
  have a := capacity_one (j := j) hc cap exactRows nd
    (full.off.lift.out (by simp : i ∈ [i,j]))
  have b := capacity_one (j := i) hc cap exactRows nd
    (full.off.lift.out (by simp : j ∈ [i,j]))
  have symm : low L j i = low L i j := by
    unfold low
    have e : (fun D : Region α => decide (¬ D j ∧ ¬ D i)) =
        (fun D : Region α => decide (¬ D i ∧ ¬ D j)) := by
      funext D
      simp [and_comm]
    rw [e]
  unfold slots at *
  rw [symm] at b
  omega

#check escape
#check prefix_receipt
#check capacity_two
#print axioms escape
#print axioms prefix_receipt
#print axioms pay_single
#print axioms capacity_one
#print axioms capacity_two
end
end H7PrefixReceipts
