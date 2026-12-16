import H7RankFourAccounts

/-! The three classes of accepted receipts and their disjointness.
Distinguish the cost of the joint row at the receiving vertex from the
order of the lower row itself. -/
namespace H7RankFourClaims
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7PetalSlots H7PureGreedy H7ResidualGreedy
open H7RankFourAccounts Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A M N R T U V : Region α} {r : Rep α} {x y : α} {e d h : Event α}
variable {I : List (Event α)} {W : FlowerOf α} {pay : Dispatch α}

structure Joint (F : Region α → Prop) (A R M : Region α) : Prop where
  real : F M
  left : Incl A M
  right : Incl R M
  least : ∀ D, F D → Incl A D → Incl R D → Incl M D

theorem Joint.unique (b : Joint F A R M) (c : Joint F A R N) : M = N :=
  incl_antisymm (b.least _ c.real c.left c.right) (c.least _ b.real b.left b.right)

theorem Joint.swap (b : Joint F A R M) : Joint F R A M :=
  ⟨b.real,b.right,b.left,fun D fd i j => b.least D fd j i⟩

theorem Joint.active (b : Joint F A R M) (fa : F A) (proper : A ≠ M) : ¬ Incl R A :=
  fun sub => proper (incl_antisymm b.left (b.least _ fa (incl_refl _) sub))

theorem joint_zero (fa : F A) : Joint F A zero A :=
  ⟨fa,incl_refl _,fun _ h => False.elim h,fun _ _ i _ => i⟩

theorem joint_single (fm : F M) (eq : step F A x = M) : Joint F A (sing F x) M := by
  have mx : M x := eq ▸ added F A x
  refine ⟨fm,eq ▸ step_incl F A x,force fm mx,?_⟩
  intro D fd ad rd
  rw [← eq]
  exact step_le fd ad (rd _ (single_self _ _))

theorem joint_of_subset (fm : F M) (eq : step F A x = M)
    (sub : Incl R M) (rx : R x) : Joint F A R M := by
  refine ⟨fm,eq ▸ step_incl F A x,sub,?_⟩
  intro D fd ad rd
  rw [← eq]
  exact step_le fd ad (rd _ rx)

theorem joint_pair (fm : F M) (m : Minimum F A M [x,y]) :
    Joint F A (pair F x y) M := by
  have lower := (grow_le_iff F fm A [x,y]).mp (show Incl (grow F A [x,y]) M by
    rw [m.1]; exact incl_refl _)
  refine ⟨fm,fun _ h => lower _ (Or.inl h),
    pair_le fm (lower _ (Or.inr (by simp))) (lower _ (Or.inr (by simp))),?_⟩
  intro D fd ad rd
  rw [← m.1]
  apply (grow_le_iff F fd _ _).mpr
  intro z hz
  rcases hz with h|h
  · exact ad _ h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact rd _ (H7Exchange.left _ _ _)
    · exact rd _ (H7Exchange.right _ _ _)

def Canonical (F : Region α → Prop) (R : Region α) :=
  R = zero ∨ ∃ x, R = sing F x

def Ordinary (F : Region α → Prop) (e h : Event α) :=
  h.1 = e.1 ∧ Joint F h.1 h.2 e.2 ∧ (Canonical F h.2 ∨ Debt F h.1 e.2)

def Arrow (F : Region α → Prop) (e h : Event α) :=
  h.2 = e.1 ∧ Joint F h.1 h.2 e.2 ∧ (∃ x, step F h.1 x = e.2) ∧ Depth F h.2 4

def Routed (I : List (Event α)) (W : FlowerOf α) (pay : Dispatch α)
    (e h : Event α) := e ∈ I ∧ h.1 = pay e ∧ h.2 = W e

def Claim (F : Region α → Prop) (I : List (Event α)) (W : FlowerOf α) (pay : Dispatch α)
    (e h : Event α) := Ordinary F e h ∨ Arrow F e h ∨ Routed I W pay e h

def Thin (F : Region α → Prop) (W : FlowerOf α) (I : List (Event α)) :=
  ∀ e ∈ I, Depth F (W e) 3 ∧ ¬ Depth F (W e) 4

def Extra (F : Region α → Prop) (h : Event α) :=
  Depth F h.2 3 ∧ ∃ M, Joint F h.1 h.2 M ∧ ∃ x, step F h.1 x = M

theorem ordinary_unique (a : Ordinary F e h) (b : Ordinary F d h) : e = d :=
  Prod.ext (a.1.symm.trans b.1) (a.2.1.unique b.2.1)

theorem arrow_unique (a : Arrow F e h) (b : Arrow F d h) : e = d :=
  Prod.ext (a.1.symm.trans b.1) (a.2.1.unique b.2.1)

theorem routed_unique (disp : Dispatches F r W I pay)
    (a : Routed I W pay e h) (b : Routed I W pay d h) : e = d :=
  disp.2 _ a.1 _ b.1 (a.2.2.symm.trans b.2.2) (a.2.1.symm.trans b.2.1)

theorem arrow_extra (a : Arrow F e h) : Extra F h :=
  ⟨shorten a.2.2.2 (by decide : 3 ≤ 4),e.2,a.2.1,a.2.2.1⟩

theorem routed_extra (disp : Dispatches F r W I pay) (thin : Thin F W I)
    (a : Routed I W pay e h) : Extra F h := by
  obtain ⟨z,rz,fs,inc,_⟩ := (disp.1 e a.1).joint
  unfold Extra
  rw [a.2.1,a.2.2]
  exact ⟨(thin e a.1).1,_,joint_of_subset fs rfl inc rz,z,rfl⟩

theorem arrow_not_routed (thin : Thin F W I)
    (a : Arrow F e h) (b : Routed I W pay d h) : False :=
  (thin d b.1).2 (b.2.2 ▸ a.2.2.2)

theorem ordinary_not_extra (u : Unique F) (a : Ordinary F e h) (b : Extra F h) : False := by
  obtain ⟨dep,M,j,x,stepx⟩ := b
  rcases a.2.2 with (zero|⟨z,eq⟩)|debt
  · obtain ⟨t,_,_,ht,_⟩ := three_distinct dep
    exact (show H7RankCap.zero t from zero ▸ ht)
  · exact no_singleton u dep z (by rw [eq]; exact incl_refl _)
  · have eq := stepx.trans (j.unique a.2.1)
    exact debt.not_one x (eq ▸ added F h.1 x) eq

theorem claim_unique (u : Unique F) (disp : Dispatches F r W I pay) (thin : Thin F W I)
    (a : Claim F I W pay e h) (b : Claim F I W pay d h) : e = d := by
  rcases a with a|a|a <;> rcases b with b|b|b
  · exact ordinary_unique a b
  · exact False.elim (ordinary_not_extra u a (arrow_extra b))
  · exact False.elim (ordinary_not_extra u a (routed_extra disp thin b))
  · exact False.elim (ordinary_not_extra u b (arrow_extra a))
  · exact arrow_unique a b
  · exact False.elim (arrow_not_routed thin a b)
  · exact False.elim (ordinary_not_extra u b (routed_extra disp thin a))
  · exact False.elim (arrow_not_routed thin b a)
  · exact routed_unique disp a b

theorem routed_paid (disp : Dispatches F r W I pay) (thin : Thin F W I) (mem : e ∈ I) :
    ∃ h, Low F r h ∧ ActiveKey h ∧ Claim F I W pay e h := by
  have slot := disp.1 e mem
  exact ⟨(pay e,W e),⟨slot.vertex,depth_closed _ (thin _ mem).1,slot.left,slot.right⟩,
    Or.inr slot.missing,Or.inr (Or.inr ⟨mem,rfl,rfl⟩)⟩

#print axioms joint_pair
#print axioms claim_unique
#print axioms routed_paid
end
end H7RankFourClaims
