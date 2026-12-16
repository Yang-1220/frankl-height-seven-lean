import H7ThreePure

/-! All-isolate conclusion from precisely two geometry interfaces.
The root gateway substitutes the actual triangle and six-core results.
No assumption of exact maximum depth, a saturated line, or a bound
on the number of labels is required. -/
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


theorem Book.raise (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (five : Five L S)
    (zeroes : Balanced L S g f) (d : Depth (real L) M r) :
    ∃ N, Depth (real L) N (r+1) := by
  have fm := depth_closed _ d
  obtain ⟨none,no⟩ := (q.quiet s rows.nodup p lines zeroes).2 M fm
  have eq : topCost L S g f M = 0 := by simp [topCost,posted,pick,none,atTop,no]
  have lo : ¬ Depth (real L) M 6 := q.no_high rows weak s p lines five zeroes
  have free := q.low_bound s rows.nodup p lines fm lo
  unfold outsideNet at free
  rw [eq,zeroes M fm] at free
  have out := three_exterior rows weak s p fm
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (ext S M).length by omega)
  have nz := (exterior.mp hz).2
  rcases List.mem_cons.mp (destination rows M z) with e | fn
  · have h : z ∈ tickets L S M top := picked.mpr ⟨hz,e⟩
    have b := List.length_pos_iff_exists_mem.mpr ⟨z,h⟩
    omega
  · have lt : Proper M (dest L M z) :=
      ⟨step_incl _ _ _,fun e => nz (e.symm ▸ (show dest L M z z from added _ _ _))⟩
    exact ⟨_,Depth.next d fn lt⟩

theorem Book.impossible (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (five : Five L S) : False := by
  have zeroes : Balanced L S g f := q.zeros rows weak s p lines five
  have deep (n : Nat) : ∃ M, Depth (real L) M n := by
    induction n with
    | zero => exact ⟨zero,Depth.base s.bottom⟩
    | succ n ih =>
      obtain ⟨M,d⟩ := ih
      exact q.raise rows weak s p lines five zeroes d
  obtain ⟨_,d⟩ := deep 6
  exact q.no_high rows weak s p lines five zeroes d

theorem no_isolated (rows : Rows L 6) (weak : Weak L) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3)
    (noTriangle : ∀ M ∈ L, ¬ TriangleAt (real L) M)
    (coreFive : ∀ M ∈ L, Depth (real L) (core (real L) M) 3 →
      ∀ S, Selection (real L) S → (pick S (core (real L) M)).length ≤ 5) : False := by
  have s := of_rows rows bottom atoms pc
  obtain ⟨S,p,_⟩ := actual_selection rows weak bottom atoms pc
  obtain ⟨g,lines⟩ := p.choices
  obtain ⟨f,q⟩ := book_exists s p lines noTriangle
  exact q.impossible rows weak s p lines (fun M fm dk => coreFive M fm dk S p)

#check no_isolated
#print axioms Book.raise
#print axioms Book.impossible
#print axioms no_isolated
end
end H7Three
