import H7ThreeReserve

/-! A simultaneous half-unit bank. A noncover ticket may be divided
between its direct source and the unique benefiting cover. Marks get
priority. All shared incidences are counted simultaneously from their
actual column multiplicity. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}

open H7Line
variable {rate : Region α → α → Int}


theorem mass_le {β : Type u} {Y : List β} {f h : β → Int}
    (le : ∀ i ∈ Y, f i ≤ h i) : mass Y f ≤ mass Y h := by
  have pos := mass_nn (X := Y) (f := fun i => h i - f i) (fun i hi => by
    have := le i hi
    omega)
  rw [mass_sub] at pos
  omega

theorem mass_at {β : Type u} {Y : List β} {f : β → Int} {i : β}
    (nd : Y.Nodup) (hi : i ∈ Y) (nonneg : ∀ j ∈ Y, 0 ≤ f j) :
    f i ≤ mass Y f := by
  have h : mass Y (fun t => if t = i then f i else 0) ≤ mass Y f := by
    apply mass_le
    intro j hj
    split
    · next e => rw [e]; omega
    · exact nonneg j hj
  rw [spike nd,ite_eq_left hi] at h
  exact h

theorem mass_mul {β : Type u} (Y : List β) (c : Int) (f : β → Int) :
    mass Y (fun i => c * f i) = c * mass Y f := by
  induction Y with
  | nil => simp [mass]
  | cons a Y ih => rw [mass_cons,mass_cons,ih,Int.mul_add]

theorem one_slot {β : Type u} {Y : List β} {P : β → Prop} {c : Int}
    (nd : Y.Nodup) (nonneg : 0 ≤ c)
    (uniq : ∀ i j, P i → P j → i = j) :
    mass Y (fun i => if P i then c else 0) ≤ c := by
  by_cases h : ∃ i ∈ Y, P i
  · obtain ⟨i,hi,p⟩ := h
    have eq : mass Y (fun j => if P j then c else 0) =
        mass Y (fun j => if j = i then c else 0) := by
      apply mass_eq
      intro j _
      by_cases b : P j
      · simp [uniq j i b p,p]
      · have n : j ≠ i := fun e => b (e.symm ▸ p)
        simp [b,n]
    rw [eq,spike nd,ite_eq_left hi]; omega
  · have eq : mass Y (fun i => if P i then c else 0) = mass Y (fun _ => 0) := by
      apply mass_eq
      intro j hj
      exact ite_eq_right (fun pj => h ⟨j,hj,pj⟩)
    rw [eq,mass_zero]
    exact nonneg

def shareCell (F : Region α → Prop) (M E : Region α) (z : α) : Int :=
  if Cover F E M ∧ Shared F M E z then 1 else 0

theorem share_bound (z : α) (L : List (Region α)) (M : Region α) :
    mass L (fun E => shareCell (real L) M E z) ≤
      (if M z then 2 * extra L M z else 0) := by
  by_cases used : ∃ E, Cover (real L) E M ∧ Shared (real L) M E z
  · obtain ⟨B,b,u⟩ := used
    rw [ite_eq_left u.1]
    apply Int.le_trans _ (shared_halves (shared_many b u))
    have eq : miss L M z =
        mass L (fun E => if Cover (real L) E M ∧ ¬ E z then 1 else 0) := by
      unfold miss
      rw [← Int.one_mul ((select L (fun E => Cover (real L) E M ∧ ¬ E z)).length : Int),← tally]
      apply mass_eq
      intro E _
      split <;> simp_all
    rw [eq]
    apply mass_le
    intro E _
    unfold shareCell
    split
    · next h => rw [ite_eq_left ⟨h.1,h.2.2.1⟩]; omega
    · split <;> omega
  · have eq : mass L (fun E => shareCell (real L) M E z) = mass L (fun _ => 0) := by
      apply mass_eq
      intro E _
      exact ite_eq_right (fun h => used ⟨E,h⟩)
    rw [eq,mass_zero]
    unfold extra
    split <;> omega

def directCell (F : Region α → Prop) (marks : List α) (rate : Region α → α → Int)
    (M H : Region α) (z : α) : Int :=
  if z ∉ marks ∧ NoncoverUnit F M H z then rate H z else 0

def backCell (F : Region α → Prop) (marks : List α) (rate : Region α → α → Int)
    (M E H : Region α) (z : α) : Int :=
  if z ∉ marks ∧ Stash F M E H ∧ M z ∧ ¬ E z then 2 - rate H z else 0

def Rates (rate : Region α → α → Int) : Prop := ∀ H z, 0 ≤ rate H z ∧ rate H z ≤ 2

def Marked (F : Region α → Prop) (S : List α) (M : Region α) (marks : List α) :=
  marks.Nodup ∧ ∀ z ∈ marks, ∃ H, Mark F S M H z

theorem Direct_nn (d : Rates rate) :
    0 ≤ directCell F marks rate M H z := by
  unfold directCell
  split
  · exact (d H z).1
  · omega

theorem Back_nn (d : Rates rate) :
    0 ≤ backCell F marks rate M E H z := by
  have := (d H z).2
  unfold backCell
  split <;> omega

theorem one_noncover (s : System (real L)) (nd : L.Nodup) (d : Rates rate)
    (H : Region α) (z : α) (M : Region α) (marks : List α) :
    directCell (real L) marks rate M H z +
      mass L (fun E => backCell (real L) marks rate M E H z) ≤
        if z ∉ marks ∧ NoncoverUnit (real L) M H z then 2 else 0 := by
  unfold directCell backCell
  split
  · next h =>
      have le := one_slot (P := fun E =>
        z ∉ marks ∧ Stash (real L) M E H ∧ M z ∧ ¬ E z)
        (c := 2 - rate H z) nd (by have := (d H z).2; omega)
        (fun _ _ a b => a.2.1.unique b.2.1)
      have le' : mass L (fun E => if z ∉ marks ∧ Stash (real L) M E H ∧ M z ∧ ¬ E z
          then 2 - rate H z else 0) ≤ 2 - rate H z := by
        apply Int.le_trans _ le
        apply mass_le
        intro B _
        by_cases hb : z ∉ marks ∧ Stash (real L) M B H ∧ M z ∧ ¬ B z <;> simp [hb]
      omega
  · next bad =>
      have eq : mass L (fun E =>
          if z ∉ marks ∧ Stash (real L) M E H ∧ M z ∧ ¬ E z
          then 2 - rate H z else 0) = mass L (fun _ => 0) := by
        apply mass_eq
        intro E _
        exact ite_eq_right (fun e => bad ⟨e.1,e.2.1.units s e.2.2.1 e.2.2.2⟩)
      rw [eq,mass_zero]
      omega

theorem noncover_bound (s : System (real L)) (nd : L.Nodup) (d : Rates rate)
    (ok : Marked (real L) S M marks) (z : α) :
    (if z ∈ marks then 2 else 0) +
      mass L (fun H => directCell (real L) marks rate M H z +
        mass L (fun E => backCell (real L) marks rate M E H z)) ≤
        if M z then 2 * free L M z else 0 := by
  have le := mass_le (Y := L) (fun H _ => one_noncover s nd d H z M marks)
  apply Int.le_trans (Int.add_le_add (Int.le_refl _) le)
  by_cases h : z ∈ marks
  · obtain ⟨H,_,u⟩ := ok.2 _ h
    have mz : M z := ticket_target u.2.2.1
    have f := u.available
    simp only [h,not_true_eq_false,false_and,ite_false,mass_zero,ite_true,mz]
    omega
  have eq : mass L (fun H => if z ∉ marks ∧ NoncoverUnit (real L) M H z then 2 else 0) =
      2 * free L M z := by
    unfold free
    rw [← tally]
    apply mass_eq
    intro H hn
    have fh : real L H := hn
    by_cases q : NoncoverUnit (real L) M H z
    · have t : ¬ H z ∧ dest L H z = M ∧ ¬ Cover (real L) H M := q.2
      simp [t,h,q]
    · have t : ¬ (¬ H z ∧ dest L H z = M ∧ ¬ Cover (real L) H M) := fun h' => q ⟨fh,h'⟩
      simp [t,q]
  rw [ite_eq_right h,eq,Int.zero_add]
  by_cases mz : M z
  · rw [ite_eq_left mz]
    exact Int.le_refl _
  rw [ite_eq_right mz]
  unfold free
  have none : select L (fun H => ¬ H z ∧ dest L H z = M ∧ ¬ Cover (real L) H M) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro H hn
    exact mz (ticket_target (selected.mp hn).2.2.1)
  rw [none]
  simp

#check share_bound
#check noncover_bound
#print axioms one_slot
#print axioms share_bound
#print axioms one_noncover
#print axioms noncover_bound
end
end H7Three
