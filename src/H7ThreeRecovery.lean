import H7ThreeBudget

/-! Nonretaining lower covers, recovery, and private-label repair.
All closure and cover tests below are on actual rows, not on a weighted
projection. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo H7Line Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}


def Nonretained (F : Region α → Prop) (E M : Region α) : Prop :=
  ¬ Incl (core F M) (core F E)

structure Recovery (F : Region α → Prop) (M E H : Region α) : Prop where
  upper : Cover F E M
  low : F H
  below : Proper H E
  recoverEq : recover F M H = E

def NoncoverUnit (F : Region α → Prop) (M H : Region α) (z : α) : Prop :=
  F H ∧ ¬ H z ∧ step F H z = M ∧ ¬ Cover F H M

def Private (F : Region α → Prop) (M E : Region α) (z : α) : Prop :=
  M z ∧ ¬ E z ∧ ∀ B, Cover F B M → B ≠ E → B z

def Shared (F : Region α → Prop) (M E : Region α) (z : α) : Prop :=
  M z ∧ ¬ E z ∧ ∃ B, Cover F B M ∧ B ≠ E ∧ ¬ B z

theorem cover_without (mx : M x) (notCore : ¬ core F M x) :
    ∃ E, Cover F E M ∧ ¬ E x := by
  apply Classical.byContradiction
  intro bad
  exact notCore ⟨mx,fun E c => Classical.byContradiction (fun n => bad ⟨E,c,n⟩)⟩

theorem either (_c : Cover F E M) (mz : M z) (nz : ¬ E z) :
    Private F M E z ∨ Shared F M E z := by
  by_cases p : ∀ B, Cover F B M → B ≠ E → B z
  · exact Or.inl ⟨mz,nz,p⟩
  · right
    refine ⟨mz,nz,?_⟩
    apply Classical.byContradiction
    intro no
    exact p (fun B b ne => Classical.byContradiction (fun n => no ⟨B,b,ne,n⟩))

theorem Cover_eq_of_incl (c : Cover F E M) (b : Cover F B M) (i : Incl E B) :
    E = B := by
  apply Classical.byContradiction
  intro ne
  exact c.skip B b.low ⟨i,ne⟩ b.lt

theorem private_unique (_c : Cover F E M) (b : Cover F B M)
    (p : Private F M E z) (nz : ¬ B z) : E = B := by
  apply Classical.byContradiction
  intro no
  exact nz (p.2.2 _ b (Ne.symm no))

theorem shared_many (c : Cover (real L) E M) (p : Shared (real L) M E z) :
    2 ≤ miss L M z := by
  obtain ⟨_,ne,B,b,bne,nb⟩ := p
  have nd : [B,E].Nodup := by simp [bne]
  have sub : [B,E] ⊆ select L (fun H => Cover (real L) H M ∧ ¬ H z) := by
    intro H h
    simp at h
    rcases h with rfl | rfl
    · exact selected.mpr ⟨b.low,b,nb⟩
    · exact selected.mpr ⟨c.low,c,ne⟩
  have h := nd.length_le_of_subset sub
  simp only [List.length_cons,List.length_nil] at h
  unfold miss
  omega

/-- Recovery exists whenever the core of M is not contained in that
of E. The witness H can itself be taken to be a lower cover of E. -/
theorem recovery_exists (hc : ClosedWhenGood F) (c : Cover F E M)
    (nr : Nonretained F E M) : ∃ H, Cover F H E ∧ Recovery F M E H := by
  obtain ⟨u,ku,nu⟩ : ∃ u, core F M u ∧ ¬ core F E u := by
    apply Classical.byContradiction
    intro bad
    exact nr (fun u h => Classical.byContradiction (fun n => bad ⟨u,h,n⟩))
  obtain ⟨H,ch,nu'⟩ := cover_without (ku.2 E c) nu
  have le : Incl (fun z => H z ∨ core F M z) E :=
    fun z h => h.elim (ch.lt.1 z) (fun hz => hz.2 E c)
  have fr : F (recover F M H) := hc _ ⟨E,c.low,le⟩
  have hr : Incl H (recover F M H) := fun z h => extensive F _ z (Or.inl h)
  have ru : recover F M H u := extensive F _ u (Or.inr ku)
  have recEq : recover F M H = E := by
    apply Classical.byContradiction
    intro n
    exact ch.skip _ fr ⟨hr,fun e => nu' (e.symm ▸ ru)⟩ ⟨(cl_le_iff F c.low).mpr le,n⟩
  exact ⟨H,ch,⟨c,ch.low,ch.lt,recEq⟩⟩

theorem Recovery.pays {n : Nat} (v : Recovery F M E H) (hc : ClosedWhenGood F)
    (cap : Cap F n) (mz : M z) (ne : ¬ E z) : NoncoverUnit F M H z := by
  have hm := incl_trans v.below.1 v.upper.lt.1
  have fd := step_closed hc v.upper.high hm mz
  refine ⟨v.low,fun hz => ne (v.below.1 _ hz),?_,
    fun c => c.skip _ v.upper.low v.below v.upper.lt⟩
  apply Classical.byContradiction; intro no
  obtain ⟨B,b,i⟩ := cofinal cap v.upper.high fd ⟨step_le v.upper.high hm mz,no⟩
  have eb : Incl E B := by
    rw [← v.recoverEq]
    apply (cl_le_iff F b.low).mpr
    intro x h
    exact h.elim (fun hx => i _ (step_incl F H z _ hx)) (fun kx => kx.2 B b)
  exact ne ((Cover_eq_of_incl v.upper b eb).symm ▸ i _ (added F H z))

theorem Recovery.unique (v : Recovery F M E H) (u : Recovery F M B H) :
    E = B := v.recoverEq.symm.trans u.recoverEq

theorem Recovery.not_containing (v : Recovery F M E H) :
    ¬ Incl (core F M) H := by
  intro i
  have rh : Incl (recover F M H) H :=
    (cl_le_iff F v.low).mpr (fun z h => h.elim id (i z))
  rw [v.recoverEq] at rh
  exact v.below.2 (incl_antisymm v.below.1 rh)

theorem NoncoverUnit.unique (v : NoncoverUnit F M H z)
    (u : NoncoverUnit F N H z) : M = N := v.2.2.1.symm.trans u.2.2.1

theorem NoncoverUnit.available (v : NoncoverUnit (real L) M H z) :
    1 ≤ free L M z := by
  have h : H ∈ select L (fun B => ¬ B z ∧ dest L B z = M ∧ ¬ Cover (real L) B M) :=
    selected.mpr v
  have pos := List.length_pos_iff_exists_mem.mpr ⟨H,h⟩
  unfold free
  omega

/-- General private-label repair criterion. For any closed H strictly
below E, lying in no other lower cover, any missing z pays. Containment
of the whole core in H makes this ticket disjoint from all recovery
uses. The line configuration yielding the unique-cover property is not
assumed to hold at every eligible H. -/
theorem unique_cover_pays {n : Nat} (hc : ClosedWhenGood F) (cap : Cap F n)
    (c : Cover F E M) (fh : F H) (lt : Proper H E)
    (only : ∀ B, Cover F B M → Incl H B → B = E)
    (kh : Incl (core F M) H) (mz : M z) (ne : ¬ E z) :
    NoncoverUnit F M H z ∧ ∀ B, ¬ Recovery F M B H := by
  have hm := incl_trans lt.1 c.lt.1
  have fd := step_closed hc c.high hm mz
  refine ⟨⟨fh,fun hz => ne (lt.1 _ hz),?_,fun cv => cv.skip _ c.low lt c.lt⟩,
    fun _ r => r.not_containing kh⟩
  apply Classical.byContradiction; intro no
  obtain ⟨B,b,i⟩ := cofinal cap c.high fd ⟨step_le c.high hm mz,no⟩
  exact ne (only B b (incl_trans (step_incl F H z) i) ▸ i _ (added F H z))

/-- The exact source H in the recovered unit is counted in the free
term of the actual residual, for all selected increments at this cover. -/
theorem recovery_actual (rows : Rows L 6) (c : Cover (real L) E M)
    (nr : Nonretained (real L) E M) :
    ∃ H, Recovery (real L) M E H ∧
      ∀ z, M z → ¬ E z → NoncoverUnit (real L) M H z ∧ 1 ≤ free L M z := by
  have hc := closed_of_finite_meets (real L) rows.meet L (fun _ i => i)
  obtain ⟨H,_,v⟩ := recovery_exists hc c nr
  exact ⟨H,v,fun _ mz nz => ⟨v.pays hc rows.height mz nz,
    (v.pays hc rows.height mz nz).available⟩⟩

#check recovery_actual
#print axioms shared_many
#print axioms recovery_exists
#print axioms Recovery.pays
#print axioms Recovery.unique
#print axioms Recovery.not_containing
#print axioms unique_cover_pays
#print axioms recovery_actual
end
end H7Three
