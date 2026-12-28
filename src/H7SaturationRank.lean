import H7Saturation

/-! Consequences of saturation applied to one or two labels. All frequency
hypotheses refer to the original list L (never to the completed list). -/
namespace H7Saturation
open FranklGenerators H7Exchange H7RankCap Classical
noncomputable section
universe u
variable {α : Type u} {L : List (Region α)} {x y : α} {X : List α}
variable {h t δ r : Nat}

def Weak (L : List (Region α)) : Prop := ∀ x, 2 * off L x ≤ L.length
def Separated (L : List (Region α)) : Prop :=
  ∀ x y, (∀ D ∈ L, D x ↔ D y) → x = y

theorem same_counts (L : List (Region α)) (X : List α) (x y : α)
    (hx : ∀ z, z ∈ X ↔ z = x ∨ z = y) :
    contain L X = up L x y ∧ avoid L X = low L x y := by
  have cx : (fun D : Region α => decide (Incl (labels X) D)) =
      (fun D => decide (D x ∧ D y)) := by
    funext D
    have e : Incl (labels X) D ↔ D x ∧ D y := by
      constructor
      · intro c
        exact ⟨c x ((hx _).mpr (Or.inl rfl)),c y ((hx _).mpr (Or.inr rfl))⟩
      · intro c z hz
        rcases (hx z).mp hz with rfl | rfl
        · exact c.1
        · exact c.2
    simp only [e]
  have ax : (fun D : Region α => decide (∀ z ∈ X, ¬ D z)) =
      (fun D => decide (¬ D x ∧ ¬ D y)) := by
    funext D
    have e : (∀ z ∈ X, ¬ D z) ↔ ¬ D x ∧ ¬ D y := by
      constructor
      · intro c
        exact ⟨c x ((hx _).mpr (Or.inl rfl)),c y ((hx _).mpr (Or.inr rfl))⟩
      · intro c z hz
        rcases (hx z).mp hz with rfl | rfl
        · exact c.1
        · exact c.2
    simp only [e]
  unfold contain avoid up low
  rw [cx,ax]
  exact ⟨rfl,rfl⟩

theorem rank_short (l : Rows L h) (lb : TransversalLB L t)
    (window : h+1 ≤ t + δ) (weak : Weak L)
    (hx : ∀ z, z ∈ X ↔ z = x ∨ z = y)
    (d : Depth (completion L) (cl (completion L) (labels X)) r) :
    r < X.length + δ := by
  have nz : X ≠ [] := by
    intro e
    have a := (hx x).mpr (Or.inl rfl)
    simp [e] at a
  apply Classical.byContradiction
  intro bad
  have e := saturated_signed l lb window nz (shorten d (by omega))
  obtain ⟨cu,al⟩ := same_counts L X x y hx
  rw [cu,al] at e
  have := pair_identity L x y
  have := weak x
  have := weak y
  omega

theorem singleton_cap (l : Rows L h) (lb : TransversalLB L t)
    (window : h+1 ≤ t + δ) (weak : Weak L)
    (d : Depth (completion L) (cl (completion L) (labels [x])) r) :
    r ≤ δ := by
  have u := rank_short (x := x) (y := x) l lb window weak
    (fun z => by simp) d
  simp only [List.length_cons,List.length_nil] at u
  omega

theorem pair_cap (l : Rows L h) (lb : TransversalLB L t)
    (window : h+1 ≤ t + δ) (weak : Weak L) : PairCap (completion L) (δ+1) := by
  intro x y _ _ r d
  have u := rank_short (x := x) (y := y) (X := [x,y]) l lb window weak
    (fun z => by simp) d
  simp only [List.length_cons,List.length_nil] at u
  omega

theorem base_depth (l : Rows L h) (bottom : zero ∈ L) (x : α) :
    Depth (completion L) (cl (completion L) (labels [x])) 1 := by
  have yes : cl (completion L) (labels [x]) x :=
    extensive _ _ x (by simp [labels])
  have e : zero ≠ cl (completion L) (labels [x]) :=
    fun he => (show zero x from he.symm ▸ yes)
  exact Depth.next (Depth.base (Or.inr bottom)) (l.closed _)
    ⟨fun _ hx => False.elim hx,e⟩

/-- Defect zero cannot occur, even without separation. -/
theorem not_zero (l : Rows L h) (lb : TransversalLB L (h+1))
    (weak : Weak L) (bottom : zero ∈ L) (x : α) : False := by
  have := singleton_cap (δ := 0) l lb (by omega) weak (base_depth l bottom x)
  omega

theorem simple_at_one (l : Rows L h) (lb : TransversalLB L h)
    (weak : Weak L) (bottom : zero ∈ L) (sep : Separated L) (x : α) :
    cl (completion L) (labels [x]) = labels [x] := by
  refine incl_antisymm ?_ (extensive _ _)
  intro y hy
  have fx := l.closed (labels [x])
  have i : Incl (cl (completion L) (labels [y])) (cl (completion L) (labels [x])) := by
    apply (cl_le_iff _ fx).mpr
    intro z hz
    have : z = y := by simpa [labels] using hz
    exact this.symm ▸ hy
  have eq : cl (completion L) (labels [y]) = cl (completion L) (labels [x]) := by
    apply Classical.byContradiction
    intro ne
    have := singleton_cap (δ := 1) l lb (by omega) weak
      (Depth.next (base_depth l bottom y) fx ⟨i,ne⟩)
    omega
  have same : y = x := by
    apply sep
    intro D hd
    have fd : completion L D := Or.inr hd
    have e : ∀ z, D z ↔ Incl (cl (completion L) (labels [z])) D := by
      intro z
      rw [cl_le_iff _ fd]
      simp [Incl,labels]
    rw [e y,e x,eq]
  simp [labels,same]

theorem proper_closure (l : Rows L h) (lb : TransversalLB L t)
    (n : X.length < t) : cl (completion L) (labels X) ∈ L := by
  obtain ⟨D,dl,xd⟩ := lb X n
  have fd : completion L D := Or.inr dl
  rcases l.closed (labels X) with e | h'
  · have i := (cl_le_iff _ fd).mpr xd
    rw [e] at i
    exact False.elim (l.proper ((incl_antisymm (below_top D) i) ▸ dl))
  · exact h'

/-- Seven nonempty levels (six proper steps), transversal number ≥6.
All singleton flats are actual, and distinct point-pair flats are also
actual, of exact depth two. This does not assert that the latter contain
only their two generators, or that the entire case is impossible. -/
theorem tau_six (l : Rows L 6) (lb : TransversalLB L 6)
    (weak : Weak L) (bottom : zero ∈ L) (sep : Separated L) :
    (∀ x : α, labels [x] ∈ L) ∧
    (∀ x y : α, x ≠ y → pair (completion L) x y ∈ L ∧
       Depth (completion L) (pair (completion L) x y) 2 ∧
       ∀ r, Depth (completion L) (pair (completion L) x y) r → r ≤ 2) := by
  have sing := simple_at_one l lb weak bottom sep
  constructor
  · intro x
    rw [← sing x]
    exact proper_closure l lb (by simp)
  · intro x y ne
    have p : pair (completion L) x y ∈ L :=
      proper_closure (X := [x,y]) l lb (by simp)
    have fp : completion L (pair (completion L) x y) := Or.inr p
    refine ⟨p,?_,pair_cap (δ := 1) l lb (by decide) weak x y ne fp⟩
    apply Depth.next (base_depth l bottom x) fp
    rw [sing x]
    constructor
    · intro z hz
      have : z = x := by simpa [labels] using hz
      exact this.symm ▸ left _ _ _
    · intro e
      have yx : labels [x] y := e.symm ▸ right (completion L) x y
      exact ne (Eq.symm (by simpa [labels] using yx))

#check singleton_cap
#check pair_cap
#check tau_six
#print axioms rank_short
#print axioms singleton_cap
#print axioms pair_cap
#print axioms not_zero
#print axioms simple_at_one
#print axioms tau_six
end
end H7Saturation
