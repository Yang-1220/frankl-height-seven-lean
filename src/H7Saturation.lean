import H7RankCap

/-! H7-R09. The completed omission family is defined from an actual
finite list L of proper omissions. The artificial top is *not* in L.
For any nonempty list X with saturated closure, a choice-free relational
count gives 1 + #{rows containing X} ≤ #{rows avoiding X}. The +1 is
the single artificial top, charged to an actual avoiding row.
No rank function, transversal oracle, or selected injection is supplied. -/
namespace H7Saturation
open FranklGenerators H7Exchange H7RankCap Classical
noncomputable section
universe u
variable {α : Type u}

def top : Region α := fun _ => True
def real (L : List (Region α)) : Region α → Prop := fun D => D ∈ L
def completion (L : List (Region α)) : Region α → Prop :=
  fun D => D = top ∨ D ∈ L

/-- t is a lower bound on transversal size of the original family.
Every shorter list of labels is contained in an actual omission. -/
def TransversalLB (L : List (Region α)) (t : Nat) : Prop :=
  ∀ Z : List α, Z.length < t → ∃ D ∈ L, Incl (labels Z) D

structure Rows (L : List (Region α)) (h : Nat) : Prop where
  nodup : L.Nodup
  proper : top ∉ L
  meet : InterClosed (real L)
  height : Cap (real L) h

def contain (L : List (Region α)) (X : List α) :=
  L.filter fun D => decide (Incl (labels X) D)
def avoid (L : List (Region α)) (X : List α) :=
  L.filter fun D => decide (∀ x ∈ X, ¬ D x)

variable {F : Region α → Prop} {L : List (Region α)}
variable {D A B G : Region α} {X Y Z : List α} {h k t δ r : Nat}

theorem mem_contain : D ∈ contain L X ↔ D ∈ L ∧ Incl (labels X) D := by
  simp [contain]

theorem mem_avoid : D ∈ avoid L X ↔ D ∈ L ∧ ∀ x ∈ X, ¬ D x := by
  simp [avoid]

theorem below_top (D : Region α) : Incl D top := fun _ _ => trivial

theorem Rows.meets (l : Rows L h) : InterClosed (completion L) := by
  intro A B fa fb
  rcases fa with rfl | ha
  · simpa [top] using fb
  rcases fb with rfl | hb
  · simpa [top] using (show completion L A from Or.inr ha)
  exact Or.inr (l.meet _ _ ha hb)

theorem Rows.good (l : Rows L h) : ClosedWhenGood (completion L) := by
  apply closed_of_finite_meets _ l.meets (top :: L)
  intro D hd
  exact List.mem_cons.mpr hd

theorem Rows.closed (l : Rows L h) (A : Region α) :
    completion L (cl (completion L) A) :=
  l.good _ ⟨top,Or.inl rfl,below_top _⟩

theorem proper_source (fa : completion L A) (i : Proper A B) : A ∈ L := by
  rcases fa with e | ha
  · subst A
    exact False.elim (i.2 (incl_antisymm i.1 (below_top _)))
  · exact ha

theorem real_depth (d : Depth (completion L) A r) (ha : A ∈ L) :
    Depth (real L) A r := by
  induction d with
  | base => exact Depth.base ha
  | next prev _ i ih =>
    exact Depth.next (ih (proper_source (depth_closed _ prev) i)) ha i

theorem Rows.cap (l : Rows L h) : Cap (completion L) (h+1) := by
  intro A n d
  cases d with
  | base => omega
  | next prev _ i =>
    have := l.height _ _ (real_depth prev (proper_source (depth_closed _ prev) i))
    omega

/-- Greedy extension using only the height cap, even for infinite ground.
The rank increase certifies the actual cost of the produced extension. -/
theorem extend_aux (hc : ClosedWhenGood F) (cap : Cap F h)
    (fg : F G) (d : Depth F A r) (ag : Incl A G) (budget : h ≤ r + k) :
    ∃ Y : List α, grow F A Y = G ∧ Depth F G (r + Y.length) := by
  induction k generalizing A r with
  | zero =>
    by_cases e : A = G
    · subst G; exact ⟨[],rfl,d⟩
    · have := cap _ _ (Depth.next d fg ⟨ag,e⟩)
      omega
  | succ k ih =>
    by_cases e : A = G
    · subst G; exact ⟨[],rfl,d⟩
    obtain ⟨x,gx,ax⟩ := outside (show Proper A G from ⟨ag,e⟩)
    have ne : A ≠ step F A x := fun eq => ax (eq.symm ▸ added F A x)
    have d' := Depth.next d (step_closed hc fg ag gx) ⟨step_incl F A x,ne⟩
    obtain ⟨Y,gen,dg⟩ := ih d' (step_le fg ag gx) (by omega)
    refine ⟨x :: Y,gen,?_⟩
    rw [show r + (x :: Y).length = r + 1 + Y.length by simp; omega]
    exact dg

theorem extend (hc : ClosedWhenGood F) (cap : Cap F h)
    (fg : F G) (d : Depth F A r) (ag : Incl A G) :
    ∃ Y : List α, grow F A Y = G ∧ Depth F G (r + Y.length) :=
  extend_aux (k := h) hc cap fg d ag (by omega)

theorem grow_below (fd : F D) (ad : Incl A D) (yd : Incl (labels Y) D) :
    Incl (grow F A Y) D :=
  (grow_le_iff F fd A Y).mpr (fun x hx => hx.elim (ad x) (yd x))

theorem grow_labels (fg : F G) (e : grow F A Y = G) : Incl (labels Y) G := by
  have i : Incl (grow F A Y) G := e ▸ incl_refl _
  exact fun x hx => (grow_le_iff F fg A Y).mp i x (Or.inr hx)

/-- If Y generates G above cl(X), and Z then reaches the top, deleting
any x of X must fail. Otherwise X.erase x ++ Y ++ Z is a shorter
transversal. The no-repeat property of X is not even needed. -/
theorem escape (l : Rows L h) (lb : TransversalLB L t)
    (short : X.length + Y.length + Z.length ≤ t)
    (gen : grow (completion L) (cl (completion L) (labels X)) Y = G)
    (finish : grow (completion L) G Z = top) :
    ∀ x ∈ X, ¬ cl (completion L) (labels Y) x := by
  intro x hx hit
  have small : (X.erase x ++ Y ++ Z).length < t := by
    have := List.length_pos_iff_exists_mem.mpr ⟨x,hx⟩
    rw [List.length_append,List.length_append,List.length_erase_of_mem hx]
    omega
  obtain ⟨D,dl,cover⟩ := lb _ small
  have fd : completion L D := Or.inr dl
  have yd : Incl (labels Y) D := fun y hy =>
    cover y (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hy))))
  have zd : Incl (labels Z) D := fun z hz => cover z (List.mem_append.mpr (Or.inr hz))
  have xd : Incl (labels X) D := by
    intro z hz
    by_cases e : z = x
    · subst z; exact hit D fd yd
    · exact cover z (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl ((List.mem_erase_of_ne e).mpr hz)))))
  have gd : Incl G D := by
    rw [← gen]
    exact grow_below fd ((cl_le_iff _ fd).mpr xd) yd
  have td : Incl top D := by rw [← finish]; exact grow_below fd gd zd
  exact l.proper ((incl_antisymm (below_top D) td) ▸ dl)

/-- The actual receipt cl(Y) avoids every label of X, is not the formal
top, and determines G. In particular one receipt cannot pay two rows. -/
theorem payment (l : Rows L h) (lb : TransversalLB L t)
    (window : h+1 ≤ t + δ) (nonempty : X ≠ [])
    (d : Depth (completion L) (cl (completion L) (labels X)) (X.length + δ))
    (fg : completion L G) (xg : Incl (labels X) G) :
    ∃ B ∈ avoid L X, cl (completion L) (withLabels B X) = G := by
  obtain ⟨Y,gen,dg⟩ := extend l.good l.cap fg d ((cl_le_iff _ fg).mpr xg)
  obtain ⟨Z,finish,dt⟩ := extend l.good l.cap (show completion L top from Or.inl rfl)
    dg (below_top _)
  have := l.cap _ _ dt
  have out := escape l lb (by omega) gen finish
  let R := cl (completion L) (labels Y)
  have fr : completion L R := l.closed _
  have rl : R ∈ L := by
    rcases fr with e | hr
    · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp
        (List.length_pos_iff.mpr nonempty)
      exact False.elim (out x hx (show R x from e.symm ▸ (show top x from trivial)))
    · exact hr
  refine ⟨R,mem_avoid.mpr ⟨rl,out⟩,?_⟩
  have rg : Incl R G := (cl_le_iff _ fg).mpr (grow_labels fg gen)
  let K := cl (completion L) (withLabels R X)
  have fk : completion L K := l.closed _
  have rk : Incl R K := fun x hx => extensive _ (withLabels R X) x (Or.inl hx)
  have xk : Incl (labels X) K := fun x hx => extensive _ (withLabels R X) x (Or.inr hx)
  apply incl_antisymm
  · exact (cl_le_iff _ fg).mpr (fun x hx => hx.elim (rg x) (xg x))
  · rw [← gen]
    exact grow_below fk ((cl_le_iff _ fk).mpr xk) (incl_trans (extensive _ _) rk)

/-- General signed-count theorem, INCLUDING THE SINGLE FORMAL TOP.
The target and both counts are on the original finite row list L. -/
theorem saturated_signed (l : Rows L h) (lb : TransversalLB L t)
    (window : h+1 ≤ t + δ) (nonempty : X ≠ [])
    (d : Depth (completion L) (cl (completion L) (labels X)) (X.length + δ)) :
    1 + (contain L X).length ≤ (avoid L X).length := by
  have nd : (top :: contain L X).Nodup :=
    List.nodup_cons.mpr ⟨fun a => l.proper (mem_contain.mp a).1,
      l.nodup.sublist List.filter_sublist⟩
  have pay : ∀ G ∈ top :: contain L X, ∃ B ∈ avoid L X,
      cl (completion L) (withLabels B X) = G := by
    intro G hg
    rcases List.mem_cons.mp hg with e | h'
    · subst G
      exact payment l lb window nonempty d (Or.inl rfl) (below_top _)
    · obtain ⟨gl,xg⟩ := mem_contain.mp h'
      exact payment l lb window nonempty d (Or.inr gl) xg
  have bound := charge (fun G B => cl (completion L) (withLabels B X) = G)
    _ _ (fun _ _ _ _ _ e f => e.symm.trans f) nd pay
  rw [List.length_cons] at bound
  omega

#check saturated_signed
#print axioms Rows.cap
#print axioms extend
#print axioms escape
#print axioms payment
#print axioms saturated_signed
end
end H7Saturation
