import H7SaturationRank

/-! H7-R11. Finite signed sums on actual lists. The grouping lemma recovers
each source once by its own unique destination; neither a partition nor a
multiplicity identity is supplied. -/
namespace H7Line
open FranklGenerators H7Exchange H7RankCap H7Saturation Classical
noncomputable section
universe u v
variable {α : Type u} {β : Type v} {X : List α} {L : List (Region α)}

def mass (X : List α) (f : α → Int) : Int := (X.map f).sum

theorem mass_cons (a : α) (X : List α) (f : α → Int) :
    mass (a :: X) f = f a + mass X f := by simp [mass]

theorem mass_eq {f g : α → Int} (e : ∀ x ∈ X, f x = g x) : mass X f = mass X g :=
  congrArg List.sum (List.map_congr_left e)

theorem mass_add (X : List α) (f g : α → Int) :
    mass X (fun x => f x + g x) = mass X f + mass X g := by
  induction X with
  | nil => simp [mass]
  | cons a X ih => rw [mass_cons,mass_cons,mass_cons,ih]; omega

theorem mass_sub (X : List α) (f g : α → Int) :
    mass X (fun x => f x - g x) = mass X f - mass X g := by
  induction X with
  | nil => simp [mass]
  | cons a X ih => rw [mass_cons,mass_cons,mass_cons,ih]; omega

theorem mass_zero (X : List α) : mass X (fun _ => 0) = 0 := by
  induction X with
  | nil => simp [mass]
  | cons a X ih => rw [mass_cons,ih]; omega

theorem mass_nn {f : α → Int} (h : ∀ x ∈ X, 0 ≤ f x) : 0 ≤ mass X f := by
  induction X with
  | nil => simp [mass]
  | cons a X ih =>
    have := h a (by simp)
    have := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    rw [mass_cons]; omega

theorem swap (X : List α) (Y : List β) (f : α → β → Int) :
    mass X (fun x => mass Y (f x)) = mass Y (fun y => mass X (fun x => f x y)) := by
  induction X with
  | nil => exact (mass_zero Y).symm
  | cons a X ih =>
    rw [mass_cons,ih]
    simp only [mass_cons]
    exact (mass_add Y (f a) (fun y => mass X (fun x => f x y))).symm

theorem spike (nd : X.Nodup) (a : α) (c : Int) :
    mass X (fun x => if x = a then c else 0) = if a ∈ X then c else 0 := by
  induction X with
  | nil => simp [mass]
  | cons x X ih =>
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    rw [mass_cons,ih nd']
    by_cases e : x = a
    · subst x; simp [notin]
    · simp [e,Ne.symm e]

theorem unique_value (nd : X.Nodup) (a : α) (c : Int) :
    mass X (fun x => if a = x then c else 0) = if a ∈ X then c else 0 := by
  have e : (fun x => if a = x then c else 0) = (fun x => if x = a then c else 0) := by
    funext x
    by_cases h : x = a
    · simp [h]
    · simp [h,Ne.symm h]
  rw [e,spike nd]

theorem group_by {Y : List β} (nd : Y.Nodup) (f : α → Int) (dest : α → β)
    (lands : ∀ x ∈ X, dest x ∈ Y) :
    mass X f = mass Y (fun y => mass X (fun x => if dest x = y then f x else 0)) := by
  rw [← swap X Y (fun x y => if dest x = y then f x else 0)]
  apply mass_eq
  intro x hx
  rw [unique_value nd]; simp [lands _ hx]

def select (X : List α) (P : α → Prop) := X.filter (fun x => decide (P x))

theorem selected {P : α → Prop} {x : α} : x ∈ select X P ↔ x ∈ X ∧ P x := by
  simp [select]

theorem filtered (X : List α) (P : α → Prop) (f : α → Int) :
    mass X (fun x => if P x then f x else 0) = mass (select X P) f := by
  induction X with
  | nil => simp [mass,select]
  | cons a X ih =>
    rw [mass_cons,ih]
    by_cases h : P a <;> simp [select,h,mass_cons]

theorem tally (X : List α) (P : α → Prop) (c : Int) :
    mass X (fun x => if P x then c else 0) = c * (select X P).length := by
  rw [filtered X P (fun _ => c)]
  generalize select X P = Y
  induction Y with
  | nil => simp [mass]
  | cons a Y ih => rw [mass_cons,ih]; simp [Int.mul_add]; omega

def trace (X : List α) (D : Region α) := select X D
def m (X : List α) : Int := X.length
def score (X : List α) (D : Region α) : Int := 2 * ((trace X D).length : Int) - m X
def bit (D : Region α) (x : α) : Int := if D x then 1 else -1

theorem row_price (X : List α) (D : Region α) : score X D = mass X (bit D) := by
  induction X with
  | nil => simp [score,m,trace,select,mass]
  | cons a X ih =>
    rw [mass_cons,← ih]
    by_cases h : D a <;> simp [bit,score,m,trace,select,h] <;> omega

theorem column (L : List (Region α)) (x : α) :
    mass L (fun D => bit D x) = (L.length : Int) - 2 * (off L x : Int) := by
  induction L with
  | nil => simp [mass,off]
  | cons D L ih =>
    rw [mass_cons,ih]
    by_cases h : D x <;> simp [bit,off,h] <;> omega

theorem original (weak : Weak L) (X : List α) : 0 ≤ mass L (score X) := by
  rw [mass_eq (X := L) (f := score X) (g := fun D => mass X (bit D))
    (fun D _ => row_price X D),swap L X bit]
  apply mass_nn
  intro x _
  rw [column]
  have := weak x
  omega

#print axioms group_by
#print axioms original
end
end H7Line
