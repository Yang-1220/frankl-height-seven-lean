import H7ThreeZero
import H7PrivateLine

/-! Equality forces a completely selected ground with two-point lines,
no special, and no rank-five base. This uses strictness at the first
low positive core rather than an exact-height assumption. -/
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


def Balanced (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) := ∀ M ∈ L, surplus L S g f M = 0

theorem Correct.sending_depth (v : Correct F S g E u) (s : System F) (fe : F E)
    (h : u.sends ≠ []) : Depth F E 3 := by
  rcases v.kind h with ⟨_,_,⟨x,_,k⟩,_⟩ | ⟨d,_⟩
  · exact core_point_depth s fe k
  · exact shorten d (by decide)

theorem Correct.silent (v : Correct F S g E u) (all : ∀ x, x ∈ S) : u.sends = [] := by
  apply Classical.byContradiction; intro h
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr h)
  exact (v.source x hx).unselected (all x)

theorem Book.clear (q : Book (real L) S g f)
    (s : System (real L)) (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (zeroes : Balanced L S g f) (fm : real L M) (lo : ¬ Depth (real L) M 6)
    (prior : ∀ E ∈ L, Proper E M → (f E).sends = []) :
    residual L S M ≤ 0 := by
  have eq : mass L (fun E => toll L S g f E M) = mass L (fun _ => 0) := by
    apply mass_eq
    intro E fe
    have no : share L S (f E) E M = 0 := Classical.byContradiction (fun bad =>
      lo (base_cover (q E fe) s fm bad).1)
    have z : posted (real L) g E M (f E) = [] := by
      apply Classical.byContradiction
      intro nz
      have e := prior E fe (post_inside (q E fe) nz)
      exact nz (by simp [posted,pick,e])
    simp [toll,no,z]
  have h := zeroes M fm
  unfold surplus outflow at h
  rw [eq,mass_zero] at h
  have := q.top_bound s p lines fm
  omega

theorem Book.thin (q : Book (real L) S g f)
    (s : System (real L)) (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (zeroes : Balanced L S g f) : ∀ D, Line (real L) D → (pick S D).length ≤ 2 := by
  intro D l
  have hi := p.thin D l
  apply Classical.byContradiction; intro bad
  have pos := line_strict s p l (by omega)
  apply Int.not_le.mpr pos
  apply q.clear s p lines zeroes l.closed (fun d => by have := l.high _ d; omega)
  intro E fe lt
  apply Classical.byContradiction; intro h
  have de := (q E fe).sending_depth s fe h
  have := l.high _ (Depth.next de l.closed lt)
  omega

theorem Book.quiet (q : Book (real L) S g f)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (zeroes : Balanced L S g f) :
    (∀ x, x ∈ S) ∧ ∀ E ∈ L, (f E).sends = [] ∧ (f E).base = 0 := by
  have all := line_thin p (q.thin s p lines zeroes)
  have lo : ∀ M ∈ L, (∀ n, Depth (real L) M n → n ≤ 4) → residual L S M ≤ 0 := by
    intro M fm h
    exact q.clear s p lines zeroes fm (fun d => by have := h _ d; omega)
      (fun _ fe _ => (q _ fe).silent all)
  exact ⟨all,fun E fe => ⟨(q E fe).silent all,pure_no_base s p all nd q lo E fe⟩⟩

theorem Book.no_high (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (five : Five L S)
    (zeroes : Balanced L S g f) : ¬ Depth (real L) M 6 := by
  intro dm
  have fm := depth_closed _ dm
  obtain ⟨all,silent⟩ := q.quiet s rows.nodup p lines zeroes
  have empty := zeroes M fm
  by_cases d3 : Depth (real L) (core (real L) M) 3
  · have h := (q.three_high rows weak s p lines five dm d3).2 all
    omega
  have small : (pick S (core (real L) M)).length ≤ 2 := by
    by_cases d2 : Depth (real L) (core (real L) M) 2
    · exact q.thin s p lines zeroes _ ⟨core_closed s.good fm,d2,at_most d3⟩
    by_cases pos : 0 < (pick S (core (real L) M)).length
    · have := (small_core s p fm d2 pos).1
      omega
    · omega
  have nn : 0 ≤ mass L (spare L S g f M) := by
    apply mass_nn
    intro E fe
    have e := (silent E fe).2
    have paid := q.net s rows.nodup p lines fm fe
    have no : share L S (f E) E M = 0 := by simp [share,e]
    omega
  have out := three_exterior rows weak s p fm
  have high := q.high_bound rows s p dm
  omega

#check Book.no_high
#print axioms Book.clear
#print axioms Book.thin
#print axioms Book.quiet
#print axioms Book.no_high
end
end H7Three
