import H7ThreeSelect

/-! Exact ticket mass from the original row list, and the cover/noncover
split at every actual target. No schedule, balanced ticket count or
rank-dependent surcharge is an input. The formal top is never an extra
source row. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}

open H7Line

def dest (L : List (Region α)) (H : Region α) (z : α) := step (real L) H z

def credits (L : List (Region α)) (M : Region α) (z : α) : Int :=
  (select L (fun H => ¬ H z ∧ dest L H z = M)).length

def incoming (L : List (Region α)) (S : List α) (M : Region α) : Int :=
  mass S (credits L M)

def netAt (L : List (Region α)) (S : List α) (M : Region α) : Int :=
  incoming L S M - (pick S M).length

def miss (L : List (Region α)) (M : Region α) (z : α) : Int :=
  (select L (fun H => Cover (real L) H M ∧ ¬ H z)).length

def extra (L : List (Region α)) (M : Region α) (z : α) : Int :=
  max 0 (miss L M z - 1)

def free (L : List (Region α)) (M : Region α) (z : α) : Int :=
  (select L (fun H => ¬ H z ∧ dest L H z = M ∧ ¬ Cover (real L) H M)).length

def residual (L : List (Region α)) (S : List α) (M : Region α) : Int :=
  mass (pick S M) (extra L M) + mass (pick S M) (free L M) -
    (pick S (core (real L) M)).length

theorem destination {k : Nat} (rows : Rows L k) (H : Region α) (z : α) :
    dest L H z ∈ top :: L := by
  by_cases h : Good (real L) (add H z)
  · have hc : ClosedWhenGood (real L) := closed_of_finite_meets _ rows.meet L (fun _ i => i)
    exact List.mem_cons_of_mem _ (show dest L H z ∈ L from hc _ h)
  · have e : dest L H z = top := by
      apply incl_antisymm (below_top _)
      intro x _ N fn i
      exact False.elim (h ⟨N,fn,i⟩)
    exact List.mem_cons.mpr (Or.inl e)

theorem ticket_target (eq : dest L H z = M) : M z :=
  eq ▸ (show dest L H z z from added _ _ _)

theorem cover_lands {k : Nat} (rows : Rows L k) (c : Cover (real L) H M)
    (mz : M z) (nz : ¬ H z) : dest L H z = M := by
  have hc : ClosedWhenGood (real L) := closed_of_finite_meets _ rows.meet L (fun _ i => i)
  have fd : real L (dest L H z) := step_closed hc c.high c.lt.1 mz
  have ne : H ≠ dest L H z := fun e => nz (e.symm ▸ (show dest L H z z from added _ _ _))
  apply Classical.byContradiction
  intro bad
  exact c.skip _ fd ⟨step_incl _ _ _,ne⟩ ⟨step_le c.high c.lt.1 mz,bad⟩

theorem sums_credits {k : Nat} (rows : Rows L k) (z : α) :
    mass (top :: L) (fun M => credits L M z) = (off L z : Int) := by
  have nd : (top :: L).Nodup := List.nodup_cons.mpr ⟨rows.proper,rows.nodup⟩
  let f : Region α → Int := fun H => if ¬ H z then 1 else 0
  have eq : mass L f = (off L z : Int) := by
    have all (T : List (Region α)) : mass T f = (off T z : Int) := by
      induction T with
      | nil => simp [mass,off]
      | cons H T ih =>
        rw [mass_cons]
        by_cases hz : H z <;> simp [f,off,hz] at ih ⊢ <;> omega
    exact all L
  rw [← eq,group_by nd f (fun H => dest L H z) (fun H _ => destination rows H z)]
  apply mass_eq
  intro M _
  unfold credits
  rw [← Int.one_mul ((select L (fun H => ¬ H z ∧ dest L H z = M)).length : Int),← tally]
  apply mass_eq
  intro H _
  by_cases h : dest L H z = M <;> simp [h,f]

theorem per_label (L : List (Region α)) (z : α) :
    (off L z : Int) - mass L (fun H => if H z then 1 else 0) =
      -mass L (fun H => bit H z) := by
  induction L with
  | nil => simp [off,mass]
  | cons H L ih =>
    rw [mass_cons,mass_cons]
    by_cases h : H z <;> simp [off,bit,h] at ih ⊢ <;> omega

/-- The external ticket total is exactly the negative original signed
score, including multiplicities, on any list of selected labels. -/
theorem signed_tickets {k : Nat} (rows : Rows L k) (S : List α) :
    incoming L S top + mass L (netAt L S) = -mass L (score S) := by
  have e : mass L (netAt L S) =
      mass L (incoming L S) - mass L (fun M => ((pick S M).length : Int)) :=
    mass_sub _ _ _
  have labelsSum : mass L (fun M => ((pick S M).length : Int)) =
      mass S (fun z => mass L (fun M => if M z then 1 else 0)) := by
    rw [← swap L S (fun M z => if M z then 1 else 0)]
    apply mass_eq
    intro M _
    rw [tally, Int.one_mul]
    rfl
  have incomingSum : mass (top :: L) (incoming L S) =
      mass S (fun z => (off L z : Int)) := by
    unfold incoming
    rw [swap (top :: L) S (credits L)]
    exact mass_eq (fun z _ => sums_credits rows z)
  rw [mass_cons] at incomingSum
  rw [e,labelsSum,← Int.add_sub_assoc,incomingSum,← mass_sub]
  rw [mass_eq (X := L) (f := score S) (g := fun D => mass S (bit D))
    (fun D _ => row_price S D),swap L S bit]
  rw [mass_eq (X := S) (fun z _ => per_label L z)]
  clear e labelsSum incomingSum
  induction S with
  | nil => simp [mass]
  | cons z S ih => rw [mass_cons,mass_cons,ih]; omega

theorem core_iff (_mm : M ∈ L) (mz : M z) :
    core (real L) M z ↔ miss L M z = 0 := by
  let P := fun H => Cover (real L) H M ∧ ¬ H z
  constructor
  · intro c
    have e : select L P = [] := by
      cases he : select L P with
      | nil => rfl
      | cons H T =>
        have h : H ∈ select L P := by rw [he]; simp
        obtain ⟨_,cov,nz⟩ := selected.mp h
        exact False.elim (nz (c.2 H cov))
    change ((select L P).length : Int) = 0
    simp [e]
  · intro no
    refine ⟨mz,?_⟩
    intro H h
    apply Classical.byContradiction; intro nz
    have m : H ∈ select L P := selected.mpr ⟨h.low,h,nz⟩
    have pos := List.length_pos_iff_exists_mem.mpr ⟨H,m⟩
    change ((select L P).length : Int) = 0 at no
    omega

theorem credits_decomp {k : Nat} (rows : Rows L k) (mz : M z) :
    credits L M z = miss L M z + free L M z := by
  unfold credits miss free
  have once (P : Region α → Prop) :
      ((select L P).length : Int) = mass L (fun H => if P H then 1 else 0) := by
    rw [tally, Int.one_mul]
  rw [once,once,once,← mass_add]
  apply mass_eq
  intro H _
  by_cases c : Cover (real L) H M
  · by_cases nz : H z
    · simp [c,nz]
    · have e : dest L H z = M := cover_lands rows c mz nz
      simp [c,nz,e]
  · simp [c]

theorem outside_zero (nz : ¬ M z) : credits L M z = 0 := by
  have n : select L (fun H => ¬ H z ∧ dest L H z = M) = [] := by
    cases e : select L (fun H => ¬ H z ∧ dest L H z = M) with
    | nil => rfl
    | cons H T =>
      have h : H ∈ select L (fun H => ¬ H z ∧ dest L H z = M) := by rw [e]; simp
      exact False.elim (nz (ticket_target (selected.mp h).2.2))
  simp [credits,n]

theorem shared_halves (many : 2 ≤ miss L M z) :
    miss L M z ≤ 2 * extra L M z := by
  unfold extra
  omega

theorem split_at {k : Nat} (rows : Rows L k) (mm : M ∈ L) (S : List α) :
    netAt L S M = residual L S M := by
  let K := core (real L) M
  have cut : pick (pick S M) K = pick S K := by
    unfold pick
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    by_cases kz : K z
    · have mz : M z := kz.1
      simp [kz,mz]
    · simp [kz]
  have on : incoming L S M = mass (pick S M) (credits L M) := by
    change mass S (credits L M) = mass (select S M) (credits L M)
    rw [← filtered]
    apply mass_eq
    intro z _
    by_cases mz : M z
    · simp [mz]
    · simp [mz,outside_zero mz]
  have ones (T : List α) : (T.length : Int) = mass T (fun _ => 1) := by
    induction T with
    | nil => simp [mass]
    | cons x T ih => rw [mass_cons,← ih]; simp; omega
  have tax : ((pick S K).length : Int) =
      mass (pick S M) (fun z => if K z then 1 else 0) := by
    rw [tally,Int.one_mul]
    change _ = ((pick (pick S M) K).length : Int)
    rw [cut]
  change incoming L S M - ((pick S M).length : Int) =
    mass (pick S M) (extra L M) + mass (pick S M) (free L M) - ((pick S K).length : Int)
  rw [on,ones (pick S M),tax,← mass_add,← mass_sub,← mass_sub]
  apply mass_eq
  intro z hz
  have mz := (picked.mp hz).2
  have eq := credits_decomp rows mz
  have nn : 0 ≤ miss L M z := by unfold miss; omega
  change credits L M z - 1 = extra L M z + free L M z - (if K z then 1 else 0)
  by_cases c : K z
  · have n := (core_iff mm mz).mp c
    simp [extra,c,n,eq]
    omega
  · have n : miss L M z ≠ 0 := fun e => c ((core_iff mm mz).mpr e)
    simp [extra,c]
    omega

/-- Exact full ledger inequality before any allocation. -/
theorem actual_budget {k : Nat} (rows : Rows L k) (weak : Weak L) (S : List α) :
    incoming L S top + mass L (residual L S) ≤ 0 := by
  have eq := signed_tickets rows S
  rw [mass_eq (X := L) (fun _ mm => split_at rows mm S)] at eq
  have := original weak S
  omega

#check signed_tickets
#check actual_budget
#print axioms destination
#print axioms signed_tickets
#print axioms shared_halves
#print axioms split_at
#print axioms actual_budget
end
end H7Three
