import H7Quadrangle
import H7PrefixReceipts

/-! R08 supplement. Real ordered strategies, last-differing-bit anchor
injectivity, a full double's empty trace, and capacity on signatures.
No enumeration of all finite systems and no postulated injection. -/
namespace H7Ordered
open FranklGenerators H7Exchange H7RankCap H7Branches H7Quadrangle H7PrefixReceipts Classical
noncomputable section
universe u
variable {α : Type u}

structure Schedule (α : Type u) where
  coords : Region α
  clock : α → Nat
  stop : Nat
  inject : ∀ x y, coords x → coords y → clock x = clock y → x = y
  bound : ∀ x, coords x → clock x < stop

/-- At position x, the response uses only earlier or current universal
bits. The run is an actual omission; its full leaf trace is prescribed. -/
structure Strategy (F : Region α → Prop) (s : Schedule α) (S W U : Region α) where
  inside : Incl U s.coords
  run : Region α → Region α
  real : ∀ t, F (run t)
  trace : ∀ t, proj S (run t) = W
  bit : ∀ t x, U x → (run t x ↔ t x)
  causal : ∀ t v x, s.coords x →
    (∀ y, U y → s.clock y ≤ s.clock x → (t y ↔ v y)) → (run t x ↔ run v x)

def Active (F : Region α → Prop) (s : Schedule α) (S W U : Region α) :=
  Nonempty (Strategy F s S W U)

def anchor (F : Region α → Prop) (W U : Region α) : Region α :=
  cl F (fun x => W x ∨ U x)

def ones : Region α := fun _ => True
def except (x : α) : Region α := fun y => y ≠ x

variable {F : Region α → Prop} {s : Schedule α} {S W U V D : Region α}
variable {J : List α} {i j : α} {L H : List (Region α)}

theorem Strategy.contains (g : Strategy F s S W U) (t : Region α) :
    Incl W (g.run t) := by
  intro x hx
  have e : proj S (g.run t) x := (g.trace t).symm ▸ hx
  exact e.2

theorem Strategy.le (g : Strategy F s S W U) :
    Incl (anchor F W U) (g.run ones) :=
  (cl_le_iff F (g.real ones)).mpr (fun x h =>
    h.elim (g.contains ones x) (fun ux => (g.bit ones x ux).mpr trivial))

theorem Strategy.closed (g : Strategy F s S W U) (hc : ClosedWhenGood F) :
    F (anchor F W U) :=
  hc _ ⟨_,g.real ones,(cl_le_iff F (g.real ones)).mp g.le⟩

theorem Strategy.anchored (g : Strategy F s S W U) :
    proj S (anchor F W U) = W := by
  apply incl_antisymm
  · intro x hx
    exact g.trace ones ▸ (show proj S (g.run ones) x from ⟨hx.1,g.le x hx.2⟩)
  · intro x hx
    have t : proj S (g.run ones) x := (g.trace ones).symm ▸ hx
    exact ⟨t.1,extensive F (fun z => W z ∨ U z) x (Or.inl hx)⟩

theorem Strategy.branches (g : Strategy F s S W (labels J)) : Branches F S W J := by
  refine ⟨⟨_,g.real ones,g.trace ones,fun x hx => (g.bit ones x hx).mpr trivial⟩,?_⟩
  intro x hx
  exact ⟨_,g.real (except x),g.contains (except x),
    fun t => (g.bit _ _ hx).mp t rfl,fun y hy ne => (g.bit _ _ hy).mpr ne⟩

theorem Strategy.bit_agree (g : Strategy F s S W U) (h : Strategy F s S W V)
    (eq : anchor F W U = anchor F W V) (x : α)
    (later : ∀ y, s.clock x < s.clock y → (U y ↔ V y)) (ux : U x) : V x := by
  apply Classical.byContradiction
  intro vx
  have inc : Incl V (g.run (except x)) := by
    intro y vy
    have ne : y ≠ x := fun e => vx (e ▸ vy)
    by_cases aft : s.clock x < s.clock y
    · exact (g.bit _ _ ((later y aft).mpr vy)).mpr ne
    · have neq : s.clock y ≠ s.clock x :=
        fun e => ne (s.inject y x (h.inside _ vy) (g.inside _ ux) e)
      have a : anchor F W U y := eq.symm ▸
        (show anchor F W V y from extensive F (fun z => W z ∨ V z) y (Or.inr vy))
      apply (g.causal ones (except x) y (h.inside _ vy) ?_).mp (g.le _ a)
      intro z _ le
      exact ⟨fun _ e => by subst z; omega,fun _ => trivial⟩
  have yes : anchor F W V x := eq ▸
    (show anchor F W U x from extensive F (fun z => W z ∨ U z) x (Or.inr ux))
  have no : ¬ g.run (except x) x := fun t => (g.bit _ _ ux).mp t rfl
  exact no (yes _ (g.real _) (fun z t => t.elim (g.contains _ z) (inc z)))

theorem signature_eq (g : Strategy F s S W U) (h : Strategy F s S W V)
    (eq : anchor F W U = anchor F W V) : U = V := by
  have back : ∀ n k : Nat, n + k = s.stop →
      ∀ x, k ≤ s.clock x → (U x ↔ V x) := by
    intro n
    induction n with
    | zero =>
      intro k e x le
      exact ⟨fun ux => False.elim (by have := s.bound x (g.inside _ ux); omega),
        fun vx => False.elim (by have := s.bound x (h.inside _ vx); omega)⟩
    | succ n ih =>
      intro k e x le
      have later : ∀ y, s.clock x < s.clock y → (U y ↔ V y) :=
        fun y lt => ih (k+1) (by omega) y (by omega)
      exact ⟨g.bit_agree h eq x later,h.bit_agree g eq.symm x (fun y lt => (later y lt).symm)⟩
  exact funext fun x => propext (back s.stop 0 rfl x (Nat.zero_le _))

theorem Strategy.restrict (g : Strategy F s S W U) (meets : InterClosed F)
    (fd : F D) (ud : Incl U D) : Active F s S (proj W D) U := by
  refine ⟨⟨g.inside,fun t x => g.run t x ∧ D x,
    fun t => meets _ _ (g.real t) fd,?_,?_,?_⟩⟩
  · intro t
    refine Eq.trans ?_ (congrArg (fun X => proj X D) (g.trace t))
    funext x
    exact propext and_assoc.symm
  · intro t x hx
    exact ⟨fun a => (g.bit _ _ hx).mp a.1,fun a => ⟨(g.bit _ _ hx).mpr a,ud x hx⟩⟩
  · intro t v x cx e
    exact and_congr (g.causal t v x cx e) Iff.rfl

theorem empty_from_full (lf : Leaves F S) (hc : ClosedWhenGood F)
    (meets : InterClosed F) (pc : PairCap F 3) (ij : i ≠ j)
    (sep : ∀ x, S x → ¬ step F zero x i)
    (full : Active F s S S (labels [i,j])) : Active F s S zero (labels [i,j]) := by
  obtain ⟨g⟩ := full
  obtain ⟨T,ft,_,on⟩ := g.branches.allOn
  have fp := pair_closed hc ft (on i (by simp)) (on j (by simp))
  have clear : proj S (pair F i j) = zero := by
    apply incl_antisymm _ (fun _ h => False.elim h)
    intro x hx
    have fq := pair_closed hc fp hx.2 (left F i j)
    have strict : Proper (step F zero x) (pair F x i) :=
      ⟨step_le fq (fun _ h => False.elim h) (left F x i),
       fun e => sep x hx.1 (e.symm ▸ right F x i)⟩
    have eq := saturation pc (Depth.next (lf.deep x hx.1) fq strict) ij fp
      (pair_le fp hx.2 (left F i j))
    obtain ⟨N,fn,sn,nj,other⟩ := g.branches.off j (by simp)
    have pi : pair F x i j := eq.symm ▸ right F i j
    exact nj (pair_le fn (sn x hx.1) (other i (by simp) ij) j pi)
  rw [← clear]
  apply g.restrict meets fp
  intro x hx
  exact extensive F _ x hx

theorem ordered_double {E : List (α × α)} (lf : Leaves F S)
    (meets : InterClosed F) (hc : ClosedWhenGood F) (pc : PairCap F 3)
    (cap : Cap F 6) (p : Reps F S E) (q : Quad F E)
    (ij : i ≠ j) (sep : ∀ x, S x → ¬ step F zero x i)
    (exactH : ∀ W, W ∈ H ↔ Active F s S W (labels [i,j]))
    (nd : H.Nodup) (full : S ∈ H) : total E H ≤ 0 := by
  have z := empty_from_full lf hc meets pc ij sep ((exactH _).mp full)
  apply full_double (J := [i,j]) lf hc p q cap (by simp [ij]) rfl _ nd full ((exactH _).mpr z)
  intro W hw
  obtain ⟨g⟩ := (exactH _).mp hw
  exact g.branches

abbrev Token (α : Type u) := Region α × Region α

def actual (F : Region α → Prop) (p : Token α) := anchor F p.1 p.2

theorem actual_injective {p q : Token α}
    (hp : Active F s S p.1 p.2) (hq : Active F s S q.1 q.2)
    (eq : actual F p = actual F q) : p = q := by
  obtain ⟨W,U⟩ := p
  obtain ⟨Y,V⟩ := q
  change Active F s S W U at hp
  change Active F s S Y V at hq
  change anchor F W U = anchor F Y V at eq
  obtain ⟨g⟩ := hp
  obtain ⟨h⟩ := hq
  have w := g.anchored.symm.trans ((congrArg (proj S) eq).trans h.anchored)
  subst Y
  exact congrArg (fun Z => (W,Z)) (signature_eq g h eq)

theorem actual_nodup {P : List (Token α)} (nd : P.Nodup)
    (live : ∀ p ∈ P, Active F s S p.1 p.2) : (P.map (actual F)).Nodup := by
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have live' := fun q hq => live q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih nd' live'⟩
    intro present
    obtain ⟨q,hq,e⟩ := List.mem_map.mp present
    have eq := actual_injective (live' q hq) (live p (by simp)) e
    exact out (eq ▸ hq)

def LiveTriple (F : Region α → Prop) (s : Schedule α) (S : Region α) (p : Token α) : Prop :=
  Active F s S p.1 p.2 ∧ p.1 ≠ S ∧ Depth F (cl F p.1) 3 ∧
  ∃ J : List α, J.Nodup ∧ J.length = 3 ∧ p.2 = labels J

theorem live_real {p : Token α} (hc : ClosedWhenGood F) (h : LiveTriple F s S p) :
    F (actual F p) ∧ Triple F S (actual F p) := by
  obtain ⟨W,U⟩ := p
  change Active F s S W U ∧ W ≠ S ∧ Depth F (cl F W) 3 ∧
    (∃ J : List α, J.Nodup ∧ J.length = 3 ∧ U = labels J) at h
  obtain ⟨⟨g⟩,ne,d,J,nd,len,e⟩ := h
  subst U
  change F (anchor F W (labels J)) ∧ Triple F S (anchor F W (labels J))
  refine ⟨g.closed hc,?_⟩
  unfold Triple
  rw [g.anchored]
  refine ⟨?_,d,J,nd,len,?_,g.branches.off⟩
  · intro full
    have eq : proj S (anchor F W (labels J)) = S :=
      incl_antisymm (fun _ h => h.1) (fun x hx => ⟨hx,full _ hx⟩)
    exact ne (g.anchored.symm.trans eq)
  · intro x hx
    exact extensive F (fun z => W z ∨ labels J z) x (Or.inr hx)

/-- P is a list of distinct (trace, universal-subset) signatures. No
assumption that different signatures give different original rows. This
conclusion follows from time-ordered causality and is used in the count. -/
theorem ordered_capacity {P : List (Token α)}
    (meets : InterClosed F) (cap : Cap F 6)
    (exactRows : ∀ D, D ∈ L ↔ F D) (nd : L.Nodup)
    (full : Active F s S S (labels [i,j])) (unique : P.Nodup)
    (eligible : ∀ p ∈ P, LiveTriple F s S p)
    (one : ∀ p ∈ P, (actual F p i ∧ ¬ actual F p j) ∨
                     (actual F p j ∧ ¬ actual F p i)) :
    P.length ≤ 2 * (slots F S L i j).length := by
  obtain ⟨g⟩ := full
  have hc := closed_of_finite_meets F meets L (fun D => (exactRows D).mpr)
  have bound := capacity_two meets cap exactRows nd g.branches
  have n := actual_nodup unique (fun p hp => (eligible p hp).1)
  have small : (P.map (actual F)).length ≤
      (single F S L i j ++ single F S L j i).length := by
    apply charge (fun T R => T = R) _ _ _ n
    · intro T ht
      obtain ⟨p,hp,e⟩ := List.mem_map.mp ht
      subst T
      obtain ⟨ft,trip⟩ := live_real hc (eligible p hp)
      have tl := (exactRows _).mpr ft
      refine ⟨actual F p,List.mem_append.mpr ?_,rfl⟩
      rcases one p hp with h | h
      · exact Or.inl (mem_single.mpr ⟨tl,trip,h⟩)
      · exact Or.inr (mem_single.mpr ⟨tl,trip,h⟩)
    · exact fun _ _ _ _ _ a b => a.trans b.symm
  rw [List.length_map,List.length_append] at small
  exact Nat.le_trans small bound

#check actual_injective
#check ordered_double
#check ordered_capacity
#print axioms signature_eq
#print axioms actual_injective
#print axioms actual_nodup
#print axioms Strategy.branches
#print axioms empty_from_full
#print axioms ordered_double
#print axioms ordered_capacity
end
end H7Ordered
