import H7Saturation

/-! H7-R12. A core is the intersection of the actual lower covers,
restricted to the target. We prove its closedness and redundancy directly
from the order. The rank-three interface does not assume a basis, a
matroid, a transversal hypothesis, or a bound on any triple closure. -/
namespace H7Core
open FranklGenerators H7Exchange H7RankCap H7Saturation Classical
noncomputable section
universe u
variable {α : Type u}

structure Cover (F : Region α → Prop) (B M : Region α) : Prop where
  low : F B
  high : F M
  lt : Proper B M
  skip : ∀ D, F D → Proper B D → Proper D M → False

def core (F : Region α → Prop) (M : Region α) : Region α :=
  fun x => M x ∧ ∀ B, Cover F B M → B x

structure System (F : Region α → Prop) : Prop where
  good : ClosedWhenGood F
  cap : Cap F 6
  pc : PairCap F 3
  bottom : F zero
  atoms : ∀ x, F (labels [x])

variable {F : Region α → Prop} {L : List (Region α)}
variable {B M A D E K : Region α} {X : List α} {r n k : Nat}

theorem of_rows (l : Rows L 6) (bottom : zero ∈ L) (atoms : ∀ x, labels [x] ∈ L)
    (pc : PairCap (real L) 3) : System (real L) :=
  ⟨closed_of_finite_meets _ l.meet L (fun _ h => h),l.height,pc,bottom,atoms⟩

theorem core_le (F : Region α → Prop) (M : Region α) : Incl (core F M) M :=
  fun _ h => h.1

theorem core_closed (hc : ClosedWhenGood F) (fm : F M) : F (core F M) := by
  have i := core_le F M
  have eq : cl F (core F M) = core F M := by
    apply incl_antisymm _ (extensive _ _)
    intro z hz
    exact ⟨hz M fm i,fun B hb => hz B hb.low (fun _ h => h.2 _ hb)⟩
  exact eq ▸ hc _ ⟨M,fm,i⟩

theorem cofinal_aux (cap : Cap F n) (fm : F M) (d : Depth F B r)
    (lt : Proper B M) (budget : n ≤ r + k) :
    ∃ E, Cover F E M ∧ Incl B E := by
  induction k generalizing B r with
  | zero =>
    have := cap _ _ (Depth.next d fm lt)
    omega
  | succ k ih =>
    by_cases h : ∃ D, F D ∧ Proper B D ∧ Proper D M
    · obtain ⟨D,fd,bd,dm⟩ := h
      obtain ⟨E,cover,de⟩ := ih (Depth.next d fd bd) dm (by omega)
      exact ⟨E,cover,incl_trans bd.1 de⟩
    · exact ⟨B,⟨depth_closed F d,fm,lt,fun D fd bd dm => h ⟨D,fd,bd,dm⟩⟩,incl_refl B⟩

theorem cofinal (cap : Cap F n) (fm : F M) (fb : F B) (lt : Proper B M) :
    ∃ E, Cover F E M ∧ Incl B E :=
  cofinal_aux (k := n) cap fm (Depth.base fb) lt (by omega)

/-- The entire core, or any part of it, can be discarded from a generating
input. This statement does not assume a lower cover exists for bottom. -/
theorem restore (hc : ClosedWhenGood F) (cap : Cap F n) (fm : F M)
    (inCore : Incl A (core F M)) (gen : grow F A X = M) :
    cl F (labels X) = M := by
  have xm := grow_labels fm gen
  have sub := (cl_le_iff _ fm).mpr xm
  apply Classical.byContradiction
  intro ne
  obtain ⟨E,cover,de⟩ := cofinal cap fm (hc _ ⟨M,fm,xm⟩) ⟨sub,ne⟩
  have ae : Incl A E := fun z h => (inCore z h).2 _ cover
  have xe := incl_trans (extensive F (labels X)) de
  have me : Incl M E := by rw [← gen]; exact grow_below cover.low ae xe
  exact cover.lt.2 (incl_antisymm cover.lt.1 me)

theorem two_points (d : Depth F M 2) : ∃ x y, M x ∧ M y ∧ x ≠ y := by
  cases d with
  | next prev _ bm =>
    cases prev with
    | next _ _ ab =>
      obtain ⟨x,bx,_⟩ := outside ab
      obtain ⟨y,my,by'⟩ := outside bm
      exact ⟨x,y,bm.1 _ bx,my,fun e => by' (e ▸ bx)⟩

theorem not_atom (d : Depth F M 4) (x : α) : labels [x] ≠ M := by
  intro e
  obtain ⟨y,z,my,mz,ne⟩ := two_points (shorten d (by decide))
  rw [← e] at my mz
  simp [labels] at my mz
  exact ne (my.trans mz.symm)

/-- The pair cap is used at the actual target M, not imposed as a
generator-size assumption. Repeated labels are handled as well. -/
theorem three_needed (s : System F) (d : Depth F M 4) (g : cl F (labels X) = M) :
    3 ≤ X.length := by
  cases X with
  | nil =>
    have eq : labels ([] : List α) = zero := by funext z; simp [labels,zero]
    rw [eq,cl_id F s.bottom] at g
    obtain ⟨x,_,mx,_⟩ := two_points (shorten d (by decide))
    exact False.elim (show zero x from g.symm ▸ mx)
  | cons a Y =>
    cases Y with
    | nil =>
      rw [cl_id F (s.atoms a)] at g
      exact False.elim (not_atom d a g)
    | cons b Z =>
      cases Z with
      | nil =>
        by_cases e : a = b
        · subst b
          have eq : labels [a,a] = labels [a] := by funext z; simp [labels]
          rw [eq,cl_id F (s.atoms a)] at g
          exact False.elim (not_atom d a g)
        · have fp : pair F a b = M := g
          have r : Depth F (pair F a b) 4 := fp.symm ▸ d
          have := s.pc _ _ e (depth_closed _ r) _ r
          omega
      | cons c V => simp

/-- The core has at least three strict steps left at every row whose
depth is at least four. Hence rank ≤3 at height seven. -/
theorem core_gap (s : System F) (d : Depth F M 4) (dk : Depth F (core F M) r) :
    Depth F M (r + 3) := by
  have fm := depth_closed F d
  obtain ⟨X,gen,top⟩ := extend s.good s.cap fm dk (core_le F M)
  have len := three_needed s d (restore s.good s.cap fm (incl_refl _) gen)
  exact shorten top (by omega)

theorem core_cap (s : System F) (d : Depth F M 4) (dk : Depth F (core F M) r) :
    r ≤ 3 := by
  have := s.cap _ _ (core_gap s d dk)
  omega

theorem core_min (s : System F) (d : Depth F M 4)
    (gen : grow F (core F M) X = M) (len : X.length = 3) :
    Minimum F (core F M) M X := by
  refine ⟨gen,?_⟩
  intro Y gy
  rw [len]
  exact three_needed s d (restore s.good s.cap (depth_closed F d) (incl_refl _) gy)

theorem ordinary_min (s : System F) (d : Depth F M 4)
    (gen : grow F (core F M) X = M) (len : X.length = 3) :
    Minimum F zero M X := by
  have fm := depth_closed F d
  have z : Incl zero (core F M) := fun _ h => False.elim h
  constructor
  · have xm := grow_labels fm gen
    rw [grow_eq_cl F s.good s.bottom fm X (fun x hx =>
      hx.elim (fun h => False.elim h) (xm x))]
    have e : withLabels (zero : Region α) X = labels X := by
      funext x; simp [withLabels,labels,zero]
    rw [e]
    exact restore s.good s.cap fm (incl_refl _) gen
  · intro Y gy
    rw [len]
    exact three_needed s d (restore s.good s.cap fm z gy)

/-- A rank-three core at any row of depth at least four forces depth six,
an ordinary generating triple and the very same minimum over the core. -/
theorem core_three (s : System F) (d : Depth F M 4) (dk : Depth F (core F M) 3) :
    Depth F M 6 ∧ ∃ a b c, Minimum F zero M [a,b,c] ∧
      Minimum F (core F M) M [a,b,c] ∧ [a,b,c].Nodup ∧
      ∀ x ∈ [a,b,c], ¬ core F M x := by
  have fm := depth_closed F d
  obtain ⟨X,gen,depth⟩ := extend s.good s.cap fm dk (core_le F M)
  have len := three_needed s d (restore s.good s.cap fm (incl_refl _) gen)
  have := s.cap _ _ depth
  have l : X.length = 3 := by omega
  obtain ⟨a,b,c,e⟩ : ∃ a b c, X = [a,b,c] := by
    cases X with
    | nil => simp at l
    | cons a Y =>
      cases Y with
      | nil => simp at l
      | cons b Z =>
        cases Z with
        | nil => simp at l
        | cons c V =>
          have : V = [] := by simpa using l
          exact ⟨a,b,c,by rw [this]⟩
  subst X
  have mn := core_min s d gen l
  exact ⟨core_gap s d dk,a,b,c,ordinary_min s d gen l,mn,
    minimum_nodup F s.good fm mn,
    minimum_outside F s.good (depth_closed F dk) fm mn⟩

#check restore
#check core_gap
#check core_three
#print axioms core_closed
#print axioms cofinal
#print axioms restore
#print axioms three_needed
#print axioms core_cap
#print axioms core_three
end
end H7Core
