import H7ThreeClaims

/-! Canonical triples for actual rows with a strict rank gap of three
over a core of rank at least two. In particular this treats a rank-five
line-core row and a rank-six three-core row with one local argument.
The choice of triple maximizes the number of selected generators. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}


structure GapRow (F : Region α → Prop) (M : Region α) (r : Nat) : Prop where
  sys : System F
  closed : F M
  low : 2 ≤ r
  dk : Depth F (core F M) r
  high : ∀ n, Depth F M n → n ≤ r+3

theorem GapRow.four (d : GapRow F M r) : Depth F M 4 :=
  shorten (core_line_depth d.sys d.closed (shorten d.dk d.low)) (by decide)

theorem GapRow.depth (d : GapRow F M r) : Depth F M (r+3) :=
  core_gap d.sys d.four d.dk

theorem GapRow.core_cap (d : GapRow F M r) (n : Nat) (dep : Depth F (core F M) n) :
    n ≤ r := by
  have := d.high _ (core_gap d.sys d.four dep)
  omega

theorem GapRow.nonretained (d : GapRow F M r) (fe : F E) (lt : Proper E M) :
    Nonretained F E M := by
  intro keep
  have de := lift_rank d.dk (core_closed d.sys.good fe) keep
  have deep := core_line_depth d.sys fe (shorten de d.low)
  have hi := d.high _ (Depth.next (core_gap d.sys (shorten deep (by decide)) de) d.closed lt)
  omega

def hit (S : List α) (a : α) : Nat := if a ∈ S then 1 else 0
def selectedCount (S : List α) (a b c : α) := hit S a + hit S b + hit S c

structure Best (F : Region α → Prop) (S : List α) (M : Region α) (a b c : α) : Prop where
  gen : grow F (core F M) [a,b,c] = M
  best : ∀ x y z, grow F (core F M) [x,y,z] = M →
    selectedCount S x y z ≤ selectedCount S a b c

theorem GapRow.generators (d : GapRow F M r) :
    ∃ a b c, grow F (core F M) [a,b,c] = M := by
  obtain ⟨X,gen,dep⟩ := extend d.sys.good d.sys.cap d.closed d.dk (core_le F M)
  have l := three_needed d.sys d.four (restore d.sys.good d.sys.cap d.closed (incl_refl _) gen)
  have hi := d.high _ dep
  have eq : X.length = 3 := by omega
  obtain ⟨a,b,c,e⟩ : ∃ a b c, X = [a,b,c] := by
    cases X with
    | nil => simp at eq
    | cons a Y =>
      cases Y with
      | nil => simp at eq
      | cons b Z =>
        cases Z with
        | nil => simp at eq
        | cons c V =>
          have : V = [] := by simpa using eq
          exact ⟨a,b,c,by rw [this]⟩
  exact ⟨a,b,c,e ▸ gen⟩

theorem count_cap (S : List α) (x y z : α) : selectedCount S x y z ≤ 3 := by
  have one (a : α) : hit S a ≤ 1 := by unfold hit; split <;> omega
  unfold selectedCount
  have := one x
  have := one y
  have := one z
  omega

theorem GapRow.best_triple (d : GapRow F M r) (S : List α) :
    ∃ a b c, Best F S M a b c := by
  obtain ⟨a,b,c,e⟩ := d.generators
  suffices aux : ∀ k : Nat, ∀ u v w, grow F (core F M) [u,v,w] = M →
      3 ≤ selectedCount S u v w + k → ∃ a b c, Best F S M a b c from
    aux 3 _ _ _ e (by omega)
  intro k
  induction k with
  | zero =>
    intro u v w gen hi
    refine ⟨u,v,w,gen,?_⟩
    intro x y z _
    have := count_cap S x y z
    omega
  | succ k ih =>
    intro u v w gen hi
    by_cases p : ∃ x y z, grow F (core F M) [x,y,z] = M ∧
        selectedCount S u v w < selectedCount S x y z
    · obtain ⟨x,y,z,g,gt⟩ := p
      exact ih _ _ _ g (by omega)
    · refine ⟨u,v,w,gen,?_⟩
      intro x y z h
      exact Nat.le_of_not_gt (fun n => p ⟨x,y,z,h,n⟩)

theorem Best.minimal (q : Best F S M a b c) (d : GapRow F M r) :
    Minimum F (core F M) M [a,b,c] := core_min d.sys d.four q.gen rfl

theorem Best.nd (q : Best F S M a b c) (d : GapRow F M r) :
    [a,b,c].Nodup := minimum_nodup F d.sys.good d.closed (q.minimal d)

theorem Best.rotate (q : Best F S M a b c) (d : GapRow F M r) :
    Best F S M b c a := by
  constructor
  · have eq : withLabels (core F M) [b,c,a] = withLabels (core F M) [a,b,c] := by
      funext z
      simp [withLabels,or_assoc,or_left_comm,or_comm]
    have i : Incl (withLabels (core F M) [a,b,c]) M :=
      (grow_le_iff F d.closed _ _).mp (by rw [q.gen]; exact incl_refl M)
    rw [grow_eq_cl F d.sys.good (depth_closed F d.dk) d.closed _ (eq.symm ▸ i),eq,
      ← grow_eq_cl F d.sys.good (depth_closed F d.dk) d.closed _ i]
    exact q.gen
  · intro x y z h
    have hi := q.best x y z h
    unfold selectedCount at hi ⊢
    omega

structure Direction (F : Region α → Prop) (M : Region α) (r : Nat) (a b c : α) : Prop where
  first : Depth F (stage F M a) (r+1)
  second : Depth F (face F M a b) (r+2)
  lower : Cover F (face F M a b) M
  nr : Nonretained F (face F M a b) M
  ha : face F M a b a
  hb : face F M a b b
  mc : M c
  nc : ¬ face F M a b c
  kh : Incl (core F M) (face F M a b)

theorem Best.direction (q : Best F S M a b c) (d : GapRow F M r) :
    Direction F M r a b c := by
  have mn := q.minimal d
  have mem := minimum_in_target F d.closed mn
  have ma := mem a (by simp)
  have mb := mem b (by simp)
  have mc := mem c (by simp)
  have fs : F (stage F M a) := step_closed d.sys.good d.closed (core_le F M) ma
  have sm : Incl (stage F M a) M := step_le d.closed (core_le F M) ma
  have ff : F (face F M a b) := step_closed d.sys.good d.closed sm mb
  have fm : Incl (face F M a b) M := step_le d.closed sm mb
  have ds := Depth.next d.dk fs (prefix_strict F [] a [b,c] mn)
  have df := Depth.next ds ff (prefix_strict F [a] b [c] mn)
  have lt : Proper (face F M a b) M := by
    have h : Proper (face F M a b) (step F (face F M a b) c) :=
      prefix_strict F [a,b] c [] mn
    have e : step F (face F M a b) c = M := q.gen
    rw [e] at h
    exact h
  have cover : Cover F (face F M a b) M := by
    refine ⟨ff,d.closed,lt,?_⟩
    intro B fb i j
    have := d.high _ (Depth.next (Depth.next df fb i) d.closed j)
    omega
  have out : ¬ face F M a b c := by
    intro h
    have eq : step F (face F M a b) c = M := q.gen
    exact lt.2 ((step_of_mem F ff h).symm.trans eq)
  exact ⟨ds,df,cover,d.nonretained ff lt,step_incl F _ b _ (added F _ a),added F _ b,
    mc,out,incl_trans (step_incl F _ a) (step_incl F _ b)⟩

theorem Best.unselected_contains (q : Best F S M a b c) (d : GapRow F M r)
    (out : c ∉ S) (zs : z ∈ S) (mz : M z) : face F M a b z := by
  apply Classical.byContradiction; intro n
  have f := q.direction d
  have low := f.lower.lt.1
  have fd := step_closed d.sys.good d.closed low mz
  have ne : face F M a b ≠ step F (face F M a b) z :=
    fun e => n (e.symm ▸ added F _ _)
  have gen : grow F (core F M) [a,b,z] = M := by
    change step F (face F M a b) z = M
    apply Classical.byContradiction; intro h
    exact f.lower.skip _ fd ⟨step_incl F _ _,ne⟩ ⟨step_le d.closed low mz,h⟩
  have hi := q.best a b z gen
  simp [selectedCount,hit,zs,out] at hi
  omega

theorem Best.no_line (q : Best F S M a b c) (d : GapRow F M r)
    (ln : Line F D) (da : D a) (db : D b) (dc : D c) : False := by
  have f := q.direction d
  have nd := q.nd d
  have ab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  exact f.nc (ln.force d.sys f.lower.low da db ab f.ha f.hb c dc)

theorem Best.distinct_faces (q : Best F S M a b c) (d : GapRow F M r) :
    [face F M a b,face F M b c,face F M c a].Nodup := by
  have f := q.direction d
  have h := (q.rotate d).direction d
  have j := ((q.rotate d).rotate d).direction d
  have ab : face F M a b ≠ face F M b c := fun e => f.nc (e.symm ▸ h.hb)
  have bc : face F M b c ≠ face F M c a := fun e => h.nc (e.symm ▸ j.hb)
  have ca : face F M c a ≠ face F M a b := fun e => j.nc (e.symm ▸ f.hb)
  simp [ab,bc,Ne.symm ca]

#check GapRow.best_triple
#check Best.direction
#print axioms GapRow.nonretained
#print axioms GapRow.best_triple
#print axioms Best.rotate
#print axioms Best.direction
#print axioms Best.unselected_contains
#print axioms Best.no_line
#print axioms Best.distinct_faces
end
end H7Three
