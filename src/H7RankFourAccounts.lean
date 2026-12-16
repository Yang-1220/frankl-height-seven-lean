import H7ResidualGreedy

/-! Rank-four balance at all actual vertices. Strong pairs of incident
vertices are fixed by terminal lifting, never postulated. Global low and
upper rows are lists labelled by their own vertex. -/
namespace H7RankFourAccounts
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7PetalSlots H7PureGreedy H7ResidualGreedy Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A M N R T U V : Region α} {r : Rep α} {x y : α} {e h : Event α}

structure Supply (F : Region α → Prop) (r : Rep α) : Prop where
  fixed : Fixed F r
  distinct : ∀ A, Vertex F A → (r A).1 ≠ (r A).2
  first : ∀ A, Vertex F A → Terminal F (r A).1
  second : ∀ A, Vertex F A → Terminal F (r A).2

theorem three_distinct (d : Depth F T 3) :
    ∃ x y z, T x ∧ T y ∧ T z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases d with
  | next d₁ _ k₁ =>
    obtain ⟨x,hx,nx⟩ := outside k₁
    cases d₁ with
    | next d₂ _ k₂ =>
      obtain ⟨y,hy,ny⟩ := outside k₂
      cases d₂ with
      | next _ _ k₃ =>
        obtain ⟨z,hz,_⟩ := outside k₃
        exact ⟨x,y,z,hx,k₁.1 _ hy,k₁.1 _ (k₂.1 _ hz),
          fun e => nx (e.symm ▸ hy),fun e => nx (k₂.1 _ (e.symm ▸ hz)),
          fun e => ny (e.symm ▸ hz)⟩

theorem no_singleton (u : Unique F) (d : Depth F T 3) (x : α) :
    ¬ Incl T (sing F x) := by
  intro sub
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := three_distinct d
  have sa := sub _ ha
  have sb := sub _ hb
  have sc := sub _ hc
  by_cases eq : a = x
  · subst x
    exact bc (u _ _ _ (Ne.symm ab) (Ne.symm ac) sb sc)
  by_cases eq' : b = x
  · subst x
    exact ac (u _ _ _ ab (Ne.symm bc) sa sc)
  exact ab (u _ _ _ eq eq' sa sb)

theorem lifted (f : Family F L) (bot : F zero) (stars : Stars F) (u : Unique F)
    (cap : Cap F 6) (v : Vertex F A) :
    ∃ t : α × α, A = pair F t.1 t.2 ∧ t.1 ≠ t.2 ∧ Terminal F t.1 ∧ Terminal F t.2 := by
  obtain ⟨d,x,y,_,eq⟩ := v
  obtain ⟨a,ta,ha⟩ := terminal_above stars x
  obtain ⟨b,tb,hb⟩ := terminal_above stars y
  have ne : a ≠ b := by
    intro e
    subst b
    have sub : Incl A (sing F a) := by rw [eq]; exact pair_le (f.singles _) ha hb
    exact no_singleton u (shorten d (by decide : 3 ≤ 4)) a sub
  have fab := (counts f bot).pair ne
  have sub : Incl A (pair F a b) := by
    rw [eq]
    exact pair_le fab (force fab (H7Exchange.left _ _ _) _ ha)
      (force fab (H7Exchange.right _ _ _) _ hb)
  exact ⟨(a,b),saturation (pair_cap f bot cap) d ne fab sub,ne,ta,tb⟩

theorem supply (f : Family F L) (bot : F zero) (stars : Stars F) (u : Unique F)
    (cap : Cap F 6) (v : Vertex F A) : ∃ r, Supply F r := by
  obtain ⟨z,_⟩ := lifted f bot stars u cap v
  let r : Rep α := fun T =>
    if t : Vertex F T then Classical.choose (lifted f bot stars u cap t) else z
  have spec (T : Region α) (t : Vertex F T) :
      T = pair F (r T).1 (r T).2 ∧ (r T).1 ≠ (r T).2 ∧
        Terminal F (r T).1 ∧ Terminal F (r T).2 := by
    simp only [r,dite_eq_left t]
    exact Classical.choose_spec (lifted f bot stars u cap t)
  exact ⟨r,fun T t => (spec T t).1,fun T t => (spec T t).2.1,
    fun T t => (spec T t).2.2.1,fun T t => (spec T t).2.2.2⟩

def High (F : Region α → Prop) (e : Event α) :=
  Vertex F e.1 ∧ F e.2 ∧ Incl e.1 e.2
def Low (F : Region α → Prop) (r : Rep α) (e : Event α) :=
  Vertex F e.1 ∧ F e.2 ∧ ¬ e.2 (r e.1).1 ∧ ¬ e.2 (r e.1).2

def verts (F : Region α → Prop) (L : List (Region α)) :=
  L.filter fun A => decide (Vertex F A)
def gather (V : List (Region α)) (g : Region α → List (Region α)) :=
  V.flatMap fun A => (g A).map fun M => (A,M)
def highs (F : Region α → Prop) (L : List (Region α)) (r : Rep α) :=
  gather (verts F L) fun A => up L (r A).1 (r A).2
def lows (F : Region α → Prop) (L : List (Region α)) (r : Rep α) :=
  gather (verts F L) fun A => low L (r A).1 (r A).2

theorem mem_gather {I : List (Region α)} {g : Region α → List (Region α)} :
    e ∈ gather I g ↔ e.1 ∈ I ∧ e.2 ∈ g e.1 := by
  constructor
  · intro h
    obtain ⟨a,ma,x⟩ := List.mem_flatMap.mp h
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp x
    exact ⟨ma,md⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨e.1,h.1,List.mem_map.mpr ⟨e.2,h.2,rfl⟩⟩

theorem mem_vertex (f : Family F L) : T ∈ verts F L ↔ Vertex F T :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,fun h =>
    List.mem_filter.mpr ⟨(f.exactRows T).mpr (depth_closed _ h.1),decide_eq_true h⟩⟩

theorem mem_high (f : Family F L) (bot : F zero) (fix : Fixed F r) :
    e ∈ highs F L r ↔ High F e := by
  rw [highs,mem_gather,mem_vertex f,mem_up (counts f bot)]
  constructor
  · rintro ⟨v,fe,x,y⟩
    exact ⟨v,fe,by rw [fix _ v]; exact pair_le fe x y⟩
  · rintro ⟨v,fe,sub⟩
    rw [fix _ v] at sub
    exact ⟨v,fe,sub _ (H7Exchange.left _ _ _),sub _ (H7Exchange.right _ _ _)⟩

theorem mem_low_key (f : Family F L) (bot : F zero) :
    e ∈ lows F L r ↔ Low F r e := by
  rw [lows,mem_gather,mem_vertex f,mem_low (counts f bot)]
  rfl

theorem highs_nd (f : Family F L) (r : Rep α) : (highs F L r).Nodup := by
  have nd : (verts F L).Nodup := f.nd.sublist List.filter_sublist
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    have h : (up L (r a).1 (r a).2).Nodup := f.nd.sublist List.filter_sublist
    exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) h
  · apply List.Pairwise.imp _ nd
    intro a b ne x mx y my eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp my
    exact ne (congrArg Prod.fst eq)

theorem balance (f : Family F L) (bot : F zero) (s : Supply F r) :
    (lows F L r).length ≤ (highs F L r).length := by
  have aux (I : List (Region α)) (v : ∀ A ∈ I, Vertex F A) :
      (gather I (fun A => low L (r A).1 (r A).2)).length ≤
      (gather I (fun A => up L (r A).1 (r A).2)).length := by
    induction I with
    | nil => exact Nat.le_refl _
    | cons A I ih =>
      have h := (counts f bot).balance _ _ (s.distinct A (v A (by simp)))
      have t := ih (fun y m => v y (List.mem_cons_of_mem _ m))
      simp only [gather,List.flatMap_cons,List.length_append,List.length_map] at *
      exact Nat.add_le_add h t
  exact aux _ (fun A m => (mem_vertex f).mp m)

def ActiveKey (h : Event α) := h.2 = zero ∨ ¬ Incl h.2 h.1

theorem slack (f : Family F L) (s : Supply F r) (v : Vertex F A) :
    ∃ h, Low F r h ∧ ¬ ActiveKey h := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := three_distinct (shorten v.1 (by decide : 3 ≤ 4))
  have ex : ∃ z, A z ∧ (r A).1 ≠ z ∧ (r A).2 ≠ z := by
    by_cases x : (r A).1 = a
    · by_cases y : (r A).2 = b
      · exact ⟨c,hc,by grind,by grind⟩
      · exact ⟨b,hb,by grind,y⟩
    · by_cases y : (r A).2 = a
      · by_cases z : (r A).1 = b
        · exact ⟨c,hc,by grind,by grind⟩
        · exact ⟨b,hb,z,by grind⟩
      · exact ⟨a,ha,x,y⟩
  obtain ⟨z,az,x,y⟩ := ex
  have inside := force (depth_closed F v.1) az
  have nz : sing F z ≠ zero := fun e => (show zero z from e ▸ single_self F z)
  exact ⟨(A,sing F z),⟨v,f.singles _,fun h => x (s.first _ v _ h),
      fun h => y (s.second _ v _ h)⟩,fun h => h.elim nz (fun t => t inside)⟩

theorem impossible (f : Family F L) (bot : F zero) (s : Supply F r) (v : Vertex F A)
    (P : Event α → Event α → Prop)
    (unique : ∀ e d h, P e h → P d h → e = d)
    (pay : ∀ e, High F e → ∃ h, Low F r h ∧ ActiveKey h ∧ P e h) : False := by
  obtain ⟨z,lowz,unused⟩ := slack f s v
  have bound := balance f bot s
  have present := (mem_low_key f bot).mpr lowz
  have pos := List.length_pos_iff_exists_mem.mpr ⟨z,present⟩
  have chargeAll : ∀ e ∈ highs F L r, ∃ h ∈ (lows F L r).erase z, P e h := by
    intro e m
    obtain ⟨h,lowh,active,p⟩ := pay e ((mem_high f bot s.fixed).mp m)
    have ne : h ≠ z := fun eq => unused (eq ▸ active)
    exact ⟨h,(List.mem_erase_of_ne ne).mpr ((mem_low_key f bot).mpr lowh),p⟩
  have hard := charge P (highs F L r) ((lows F L r).erase z)
    (fun i j t _ _ => unique i j t) (highs_nd f r) chargeAll
  rw [List.length_erase_of_mem present] at hard
  omega

#print axioms supply
#print axioms balance
#print axioms highs_nd
#print axioms slack
#print axioms impossible
end
end H7RankFourAccounts
