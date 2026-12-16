import H7ThreeBonus

/-! Closed arithmetic for the three-core, then simultaneous
nonnegativity and equality on every actual row. -/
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


def Five (L : List (Region α)) (S : List α) : Prop :=
  ∀ M ∈ L, Depth (real L) (core (real L) M) 3 →
    (pick S (core (real L) M)).length ≤ 5

theorem bonus_arith {p q m : Nat} {n : Int} (out : 3 ≤ p) (size : m ≤ 5)
    (few : q ≤ 1 → 5 ≤ p) (nn : 0 ≤ n) (credit : 2 ≤ q → (q : Int) * bonus p q ≤ n) :
    0 ≤ 12 * (p : Int) - 12 * (m : Int) + n ∧
    (q = 3 → 0 < 12 * (p : Int) - 12 * (m : Int) + n) := by
  by_cases h : q ≤ 1
  · have := few h
    omega
  have g := credit (by omega)
  unfold bonus at g
  by_cases t : p = 3
  · rw [ite_eq_left t] at g
    split at g <;> omega
  · rw [ite_eq_right t] at g
    omega

theorem Book.three_high (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (five : Five L S)
    (dm : Depth (real L) M 6) (dk : Depth (real L) (core (real L) M) 3) :
    0 ≤ surplus L S g f M ∧ ((∀ x, x ∈ S) → 0 < surplus L S g f M) := by
  have fm := depth_closed _ dm
  have d : GapRow (real L) M 3 := ⟨s,fm,by decide,dk,rows.height M⟩
  obtain ⟨a,b,c,t⟩ := d.plan p lines
  have nn := mass_nn (q.tall s rows.nodup p lines fm (shorten dk (by decide)))
  have v := bonus_arith (three_exterior rows weak s p fm) (five M fm dk)
    (t.exterior_five s p lines) nn (t.sum_gain q rows weak s p lines d)
  have h := q.high_bound rows s p dm
  refine ⟨Int.le_trans v.1 h,?_⟩
  intro all
  have three : selectedCount S a b c = 3 := by simp [selectedCount,hit,all]
  exact Int.lt_of_lt_of_le (v.2 three) h

theorem Book.nonnegative (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (five : Five L S) :
    ∀ M ∈ L, 0 ≤ surplus L S g f M := by
  intro M fm
  by_cases dm : Depth (real L) M 6
  · by_cases dk : Depth (real L) (core (real L) M) 2
    · by_cases hi : Depth (real L) (core (real L) M) 3
      · exact (q.three_high rows weak s p lines five dm hi).1
      · exact q.line_high rows weak s p lines dm dk hi
    · exact q.small_high rows weak s p lines dm dk
  · exact Int.le_trans (q.top_bound s p lines fm) (q.low_bound s rows.nodup p lines fm dm)

theorem Book.zeros (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (five : Five L S) :
    ∀ M ∈ L, surplus L S g f M = 0 :=
  fun _ h => q.equality rows weak s p lines (q.nonnegative rows weak s p lines five) h

#check Book.zeros
#print axioms bonus_arith
#print axioms Book.three_high
#print axioms Book.nonnegative
#print axioms Book.zeros
end
end H7Three
