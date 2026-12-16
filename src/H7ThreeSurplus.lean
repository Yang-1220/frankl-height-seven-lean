import H7ThreeShares

/-! A global accounting identity with conservative twelfth charges.
No bijection of demands and receipts is supplied as an assumption. -/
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


def toll (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) (E M : Region α) : Int :=
  12 * ((posted (real L) g E M (f E)).length : Int) + share L S (f E) E M

def topCost (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) (E : Region α) : Int :=
  12 * ((posted (real L) g E top (f E)).length : Int) + atTop L S (f E) E

def outsideNet (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) (E : Region α) : Int :=
  12 * ((tickets L S E top).length : Int) - topCost L S g f E

def outflow (u : Sheet α) : Int := 12 * (u.sends.length : Int) + 12 * (u.base : Int)

def spare (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) (M E : Region α) : Int :=
  6 * bank L S g (f M).marks M E - toll L S g f E M

def surplus (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) (M : Region α) : Int :=
  12 * residual L S M + outsideNet L S g f M + outflow (f M) -
    mass L (fun E => toll L S g f E M)

theorem Book.outgoing (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g) (fe : real L E) :
    outflow (f E) ≤ topCost L S g f E + mass L (toll L S g f E) := by
  have b := base_total rows weak s p fe (q E fe)
  have a := route_special rows s lines (q E fe)
  rw [mass_cons] at a
  unfold toll topCost outflow
  rw [mass_add,mass_mul]
  omega

theorem Book.total (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g) :
    mass L (surplus L S g f) ≤ 0 := by
  have costs := mass_le (Y := L) (fun _ he => q.outgoing rows weak s p lines he)
  rw [mass_add,swap L L (toll L S g f)] at costs
  have gross := actual_budget rows weak S
  rw [incoming_eq] at gross
  unfold surplus outsideNet
  rw [mass_sub,mass_add,mass_add,mass_mul,mass_sub,mass_mul]
  omega

theorem Book.top_bound (q : Book (real L) S g f)
    (s : System (real L)) (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (fe : real L E) : 0 ≤ outsideNet L S g f E := by
  have v := q E fe
  have b := v.afford (M := top) s p lines
  unfold outsideNet topCost atTop
  split
  · next h =>
      have e := (v.baseCase h.1).2.1
      have pos := List.length_pos_iff.mpr h.2
      have a : posted (real L) g E top (f E) = [] := by simp [posted,pick,e]
      rw [a]
      simp; omega
  · omega

theorem Book.top_six (q : Book (real L) S g f)
    (rows : Rows L 6) (p : Selection (real L) S) (d : Depth (real L) M 6) :
    outsideNet L S g f M = 12 * ((ext S M).length : Int) := by
  obtain ⟨_,none,no⟩ := (q M (depth_closed _ d)).high d
  have a : tickets L S M top ⊆ ext S M := fun _ h => (picked.mp h).1
  have b : ext S M ⊆ tickets L S M top := fun _ h =>
    picked.mpr ⟨h,own_top rows d (exterior.mp h).2⟩
  have na : (ext S M).Nodup := p.nd.sublist List.filter_sublist
  have e := Nat.le_antisymm ((tickets_nd p).length_le_of_subset a) (na.length_le_of_subset b)
  simp [outsideNet,topCost,atTop,posted,pick,none,no,e]

theorem Book.low_bound (q : Book (real L) S g f)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (fm : real L M) (lo : ¬ Depth (real L) M 6) :
    outsideNet L S g f M ≤ surplus L S g f M := by
  have a := bank_bound (g := g) s nd (q M fm).control p
  have charge : mass L (fun E => toll L S g f E M) ≤
      mass L (fun E => 6 * bank L S g (f M).marks M E) := by
    apply mass_le
    intro E fe
    have n : share L S (f E) E M = 0 := by
      apply Classical.byContradiction; intro h
      exact lo (base_cover (q E fe) s fm h).1
    have := q.paid s nd p lines fm fe
    unfold toll
    omega
  rw [mass_mul] at charge
  have eq := (q M fm).low lo
  unfold surplus outflow
  omega

theorem Book.high_bound (q : Book (real L) S g f)
    (rows : Rows L 6) (s : System (real L)) (p : Selection (real L) S)
    (d : Depth (real L) M 6) :
    12 * ((ext S M).length : Int) - 12 * ((pick S (core (real L) M)).length : Int) +
      mass L (spare L S g f M) ≤ surplus L S g f M := by
  have u := q M (depth_closed _ d)
  have b := bank_bound (g := g) s rows.nodup u.control p
  obtain ⟨_,none,no⟩ := u.high d
  unfold spare surplus outflow
  rw [mass_sub,mass_mul,q.top_six rows p d,none,no]
  simp only [List.length_nil]
  omega

theorem Book.equality (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (all : ∀ M ∈ L, 0 ≤ surplus L S g f M) (fm : real L M) :
    surplus L S g f M = 0 := by
  have a := mass_at rows.nodup (show M ∈ L from fm) all
  have b := q.total rows weak s p lines
  have c := all M fm
  omega

#check Book.total
#check Book.high_bound
#print axioms Book.outgoing
#print axioms Book.total
#print axioms Book.top_bound
#print axioms Book.top_six
#print axioms Book.low_bound
#print axioms Book.high_bound
#print axioms Book.equality
end
end H7Three
