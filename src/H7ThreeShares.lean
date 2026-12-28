import H7ThreeRoutes

/-! Base certificates in twelfths. For a rank-five sender with no top
ticket, set t=3,4,6 according as its total number of selected outsiders
is 4,5,or at least 6. Allocate t twelfths at every actual nonempty
destination. We only need the sum to cover one unit, not to equal it. -/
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

variable {u : Sheet α} {f : Region α → Sheet α}


def baseRate (a : Nat) : Int := if a ≤ 4 then 3 else if a = 5 then 4 else 6

def share (L : List (Region α)) (S : List α) (u : Sheet α)
    (E M : Region α) : Int :=
  if u.base ≠ 0 ∧ tickets L S E top = [] ∧ tickets L S E M ≠ []
    then baseRate (ext S E).length else 0

def atTop (L : List (Region α)) (S : List α) (u : Sheet α)
    (E : Region α) : Int :=
  if u.base ≠ 0 ∧ tickets L S E top ≠ [] then 12 else 0

theorem share_cap : 0 ≤ share L S u E M ∧ share L S u E M ≤ 6 := by
  unfold share baseRate
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem share_data (pos : share L S u E M ≠ 0) :
    u.base ≠ 0 ∧ tickets L S E top = [] ∧ tickets L S E M ≠ [] ∧
    share L S u E M = baseRate (ext S E).length := by
  unfold share at pos ⊢
  split at pos
  · next h => exact ⟨h.1,h.2.1,h.2.2,ite_eq_left h⟩
  · exact False.elim (pos rfl)

theorem share_low (cv : Cover (real L) E M) (small : (ext S M).length = 3) :
    ((gap S M E).length ≤ 2 → share L S u E M ≤ 4) ∧
    ((gap S M E).length ≤ 1 → share L S u E M ≤ 3) := by
  have a := ext_partition cv.lt.1 S
  unfold share baseRate
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem base_cover (q : Correct (real L) S g E u) (s : System (real L))
    (fm : real L M) (pos : share L S u E M ≠ 0) :
    Depth (real L) M 6 ∧ Cover (real L) E M ∧ u.sends = [] ∧
      (¬ Depth (real L) (core (real L) E) 2) ∧ 0 < (gap S M E).length := by
  obtain ⟨nz,_,posted',_⟩ := share_data pos
  obtain ⟨_,none,d,_,small,_⟩ := q.baseCase nz
  obtain ⟨dm,cv⟩ := five_below s fm d (ticket_subset posted')
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr posted')
  exact ⟨dm,cv,none,small,List.length_pos_iff_exists_mem.mpr ⟨z,tickets_gap hz⟩⟩

theorem base_arith {a t : Nat} (lo : 3 ≤ a)
    (h : (a : Int) ≤ ((a : Int) - 3) * (t : Int)) :
    12 ≤ baseRate a * (t : Int) := by
  by_cases small : a ≤ 4
  · unfold baseRate
    rw [ite_eq_left small]
    have e : a = 3 ∨ a = 4 := by omega
    rcases e with rfl | rfl <;> simp at h <;> omega
  by_cases eq : a = 5
  · subst a
    simp at h
    simp [baseRate]; omega
  have many : 2 ≤ t := by
    apply Classical.byContradiction; intro n
    have e : t = 0 ∨ t = 1 := by omega
    rcases e with rfl | rfl <;> simp at h <;> omega
  simp [baseRate,small,eq]
  omega

theorem share_total (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (fe : real L E) (base : u.base ≠ 0)
    (none : tickets L S E top = []) :
    12 ≤ mass L (share L S u E) := by
  let a := (ext S E).length
  let lands := fun M => tickets L S E M ≠ []
  let t := (select L lands).length
  have lo : 3 ≤ a := three_exterior rows weak s p fe
  have bound : (a : Int) ≤ ((a : Int) - 3) * (t : Int) := by
    have e : (a : Int) = mass L (fun M => ((tickets L S E M).length : Int)) :=
      route_actual rows none
    apply Int.le_trans (Int.le_of_eq e)
    change _ ≤ ((a : Int)-3) * ((select L lands).length : Int)
    rw [← tally]
    apply mass_le
    intro M fm
    by_cases hm : lands M
    · rw [ite_eq_left hm]
      have i := (ticket_subset hm).1
      have b := ext_partition i S
      have c := three_exterior rows weak s p fm
      have d := (tickets_nd (L := L) (E := E) (M := M) p).length_le_of_subset tickets_gap
      unfold a
      omega
    · rw [ite_eq_right hm]
      have h : tickets L S E M = [] := Classical.byContradiction hm
      simp [h]
  apply Int.le_trans (base_arith lo bound)
  change baseRate a * ((select L lands).length : Int) ≤ _
  rw [← tally]
  apply mass_le
  intro M _
  by_cases h : tickets L S E M = []
  · simp [lands,h,share]
  · simp [lands,h,share,base,none,a]

theorem base_total (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (fe : real L E) (q : Correct (real L) S g E u) :
    12 * (u.base : Int) ≤ atTop L S u E + mass L (share L S u E) := by
  have nn : 0 ≤ mass L (share L S u E) := mass_nn (fun _ _ => share_cap.1)
  by_cases h : u.base = 0
  · simp [atTop,h,nn]
  have eq := (q.baseCase h).1
  by_cases none : tickets L S E top = []
  · have le := share_total rows weak s p fe h none
    simp [atTop,none,eq]
    omega
  · simp [atTop,none,eq]; omega

#check base_total
#check base_cover
#print axioms share_low
#print axioms base_cover
#print axioms base_arith
#print axioms share_total
#print axioms base_total
end
end H7Three
