import H7WeakGround
import H7Forced

namespace H7ReducedRows
open H7Profile H7WeakGround FranklGenerators H7Exchange H7RankCap
open H7OrderedMargins H7DeepSlice H7Forced H7ResidualGreedy Classical
noncomputable section

/- Every point ranges only over realized nonzero columns. -/
abbrev Point (T : Rows) := { w : Word // w ∈ T.flatten }
def missing (T : Rows) (a : Row) : Region (Point T) := fun x => x.val ∉ a
def omitted (T : Rows) := T.map (missing T)
def system (T : Rows) (D : Region (Point T)) := ∃ a ∈ T, D = missing T a

variable {T : Rows} {U : Row}

theorem nd_of_map {α β : Type} (f : α → β) {L : List α}
    (nd : (L.map f).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    exact List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_map.mpr ⟨x,h,rfl⟩),ih nd.2⟩

theorem exhaustive (g : Ground T U) :
    ∃ G : List (Point T), G.Nodup ∧ ∀ x, x ∈ G := by
  let bind : {w // w ∈ U} → Point T := fun w => ⟨w.val,(g.2 _).mp w.property⟩
  have n : U.attach.Nodup := by
    apply nd_of_map Subtype.val
    change U.attach.unattach.Nodup
    rw [List.unattach_attach]
    exact g.1
  refine ⟨U.attach.map bind, nodup_map_on _ _ n ?_, ?_⟩
  · intro a _ b _ e
    exact Subtype.ext (congrArg (fun u : Point T => u.val) e)
  · intro x
    exact List.mem_map.mpr ⟨⟨x.val,(g.2 _).mpr x.property⟩,List.mem_attach _ _,rfl⟩

theorem anti {a b : Row} (hb : b ∈ T) :
    Incl (missing T a) (missing T b) ↔ sub readWord b a := by
  constructor
  · intro h w hw
    apply Classical.byContradiction
    intro bad
    exact h ⟨w,List.mem_flatten.mpr ⟨b,hb,hw⟩⟩ bad hw
  · intro h w hw t
    exact hw (h w.val t)

theorem strict_anti {a b : Row} (ha : a ∈ T) (hb : b ∈ T)
    (h : Proper (missing T a) (missing T b)) : strict readWord b a := by
  refine ⟨(anti hb).mp h.1,?_⟩
  intro bad
  exact h.2 (incl_antisymm h.1 ((anti ha).mpr bad))

theorem nd (ht : valid readWord T) : (omitted T).Nodup := by
  apply nodup_map_on _ _ ht.2.1
  intro a ha b hb e
  have ab : Incl (missing T a) (missing T b) := e ▸ incl_refl _
  have ba : Incl (missing T b) (missing T a) := e ▸ incl_refl _
  exact ht.2.2.2.1 a ha b hb (fun w => ⟨(anti ha).mp ba w,(anti hb).mp ab w⟩)

theorem exact_rows (D : Region (Point T)) : D ∈ omitted T ↔ system T D := by
  rw [omitted,List.mem_map]
  exact ⟨fun ⟨r,hr,e⟩ => ⟨r,hr,e.symm⟩,fun ⟨r,hr,e⟩ => ⟨r,hr,e.symm⟩⟩

theorem frequencies (S : Rows) (x : Point T) :
    (containing (S.map (missing T)) x).length + occ readWord S x.val = S.length := by
  induction S with
  | nil => simp [containing,occ]
  | cons a l ih =>
    unfold containing occ at *
    by_cases h : x.val ∈ a
    · simp only [List.map_cons,List.filter_cons,List.countP_cons, missing,readWord,
        h,not_true_eq_false,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,
        List.length_cons] at *
      omega
    · simp only [List.map_cons,List.filter_cons,List.countP_cons,missing,readWord,
        h,not_false_eq_true,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,
        List.length_cons] at *
      omega

theorem weak (bad : Bad T) : Weak (omitted T) := by
  intro x
  have fw := bad.2 x.val
  have q := frequencies T x
  unfold omitted
  rw [List.length_map]
  omega

theorem meets (ht : valid readWord T) : InterClosed (system T) := by
  rintro A B ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  obtain ⟨c,hc,h⟩ := ht.2.2.2.2.1 a ha b hb
  refine ⟨c,hc,?_⟩
  funext x
  apply propext
  exact ⟨fun f hx => ((h x.val).mp hx).elim f.1 f.2,
         fun f => ⟨fun ha => f ((h x.val).mpr (.inl ha)), fun hb => f ((h x.val).mpr (.inr hb))⟩⟩

theorem collision (m : Minimal T U) : Collision (system T) := by
  intro x
  obtain ⟨a,ha,b,hb,no,yes,same⟩ := minimal_collision_away m x.val x.property
  refine ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,no,fun h => h yes,?_⟩
  intro y ne
  exact not_congr (same y.val (fun e => ne (Subtype.ext e)))

theorem proper (ht : valid readWord T) : ProperRows (system T) := by
  rintro D ⟨a,ha,rfl⟩
  obtain ⟨w,hw⟩ := ht.2.2.1 a ha
  exact ⟨⟨w,List.mem_flatten.mpr ⟨a,ha,hw⟩⟩,fun h => h hw⟩

theorem closed (ht : valid readWord T) : ClosedWhenGood (system T) :=
  closed_of_finite_meets _ (meets ht) (omitted T) (fun _ d => (exact_rows _).mpr d)

theorem bottom (ht : valid readWord T) : system T zero := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ht.1
  have d : system T (cl (system T) zero) :=
    closed ht _ ⟨_,⟨a,ha,rfl⟩,fun _ h => False.elim h⟩
  have e : cl (system T) zero = zero := by
    apply incl_antisymm _ (extensive _ _)
    intro x h
    obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp x.property
    exact h _ ⟨b,hb,rfl⟩ (fun _ z => False.elim z) hx
  exact e ▸ d

theorem family (m : Minimal T U) : Family (system T) (omitted T) := by
  refine ⟨exact_rows,nd m.1.1,weak m.1,?_,meets m.1.1⟩
  intro x
  obtain ⟨D,_,fd,_,dx,_⟩ := collision m x
  apply closed m.1.1 (labels [x])
  refine ⟨D,fd,?_⟩
  intro y hy
  have e : y = x := by simpa [labels] using hy
  exact e.symm ▸ dx

/-- Eight members, with seven strict inclusions. -/
def NoEight {α : Type _} (F : Region α → Prop) :=
  ∀ A B C D E H K N, F A → F B → F C → F D → F E → F H → F K → F N →
    Proper A B → Proper B C → Proper C D → Proper D E →
    Proper E H → Proper H K → Proper K N → False

theorem cap_of_no_eight {α : Type _} {F : Region α → Prop} (h : NoEight F) :
    Cap F 6 := by
  intro D r d
  apply Classical.byContradiction
  intro bad
  have dep : Depth F D 7 := shorten d (by omega)
  cases dep with
  | next d h8 p7 =>
    cases d with
    | next d h7 p6 =>
      cases d with
      | next d h6 p5 =>
        cases d with
        | next d h5 p4 =>
          cases d with
          | next d h4 p3 =>
            cases d with
            | next d h3 p2 =>
              cases d with
              | next d h2 p1 =>
                exact h _ _ _ _ _ _ _ _ (depth_closed F d) h2 h3 h4 h5 h6 h7 h8
                  p1 p2 p3 p4 p5 p6 p7

theorem no_eight (ht : valid readWord T) : NoEight (system T) := by
  rintro A B C D E H K N ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
    ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ ⟨z,hz,rfl⟩ hab hbc hcd hde hef hfg hgz
  exact ht.2.2.2.2.2 z hz g hg f hf e he d hd c hc b hb a ha
    (strict_anti hg hz hgz) (strict_anti hf hg hfg) (strict_anti he hf hef)
    (strict_anti hd he hde) (strict_anti hc hd hcd) (strict_anti hb hc hbc)
    (strict_anti ha hb hab)

theorem cap (ht : valid readWord T) : Cap (system T) 6 :=
  cap_of_no_eight (no_eight ht)

theorem rank_three (m : Minimal T U) : PairCap (system T) 3 := by
  obtain ⟨G,ng,all⟩ := exhaustive m.2.1
  have f := family m
  have bot := bottom m.1.1
  have c := cap m.1.1
  have p := proper m.1.1
  have coll := collision m
  exact H7RankFourFinal.rank_three f (H7Forced.stars f bot c p coll) bot
    (H7Forced.unique_predecessor f bot c p coll) c ng all

end
end H7ReducedRows
#print axioms H7ReducedRows.family
#print axioms H7ReducedRows.cap
#print axioms H7ReducedRows.rank_three

