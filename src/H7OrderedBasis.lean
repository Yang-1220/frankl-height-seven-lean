import H7Ordered

/-! H7-R17: reverse-delete the exterior labels of each actual closed row.
The survivors are universal toggles.  For every survivor a closed off-row
preserves earlier bits as well as every other survivor.  Their intersections
give the required causal strategy.  This proves surjectivity onto real rows,
the missing direction of the ordered anchor bijection. -/
namespace H7OrderedBasis
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered Classical
noncomputable section
universe u
variable {α : Type u}
variable {F : Region α → Prop} {s : Schedule α} {S D U V : Region α}
variable {k : Nat} {i : α}

structure Off (F : Region α → Prop) (s : Schedule α) (S D U : Region α)
    (i : α) (E : Region α) : Prop where
  closed : F E
  small : Incl E D
  keep : Incl (proj S D) E
  miss : ¬ E i
  others : ∀ x, U x → x ≠ i → E x
  earlier : ∀ x, s.coords x → D x → s.clock x < s.clock i → E x

/-- During reverse deletion, all bits with clock below k have not yet
    been processed. All surviving later bits have a valid off-witness. -/
structure Cut (F : Region α → Prop) (s : Schedule α) (S D U : Region α)
    (k : Nat) : Prop where
  inside : Incl U s.coords
  part : Incl U D
  span : anchor F (proj S D) U = D
  early : ∀ x, s.coords x → D x → s.clock x < k → U x
  good : ∀ i, U i → k ≤ s.clock i → ∃ E, Off F s S D U i E

theorem start (fd : F D) (cover : ∀ x, S x ∨ s.coords x) :
    Cut F s S D (fun x => s.coords x ∧ D x) s.stop := by
  refine ⟨fun _ h => h.1,fun _ h => h.2,?_,fun _ c d _ => ⟨c,d⟩,?_⟩
  · apply incl_antisymm
    · exact (cl_le_iff _ fd).mpr (fun _ h => h.elim And.right And.right)
    · intro x hx
      apply extensive F _ x
      exact (cover x).elim (fun sx => Or.inl ⟨sx,hx⟩) (fun cx => Or.inr ⟨cx,hx⟩)
  · intro i hi le
    exact False.elim (Nat.not_lt_of_le le (s.bound i hi.1))

theorem drop_one (hc : ClosedWhenGood F) (fd : F D)
    (p : Cut F s S D U (k+1)) : ∃ V, Cut F s S D V k := by
  by_cases hit : ∃ i, U i ∧ s.clock i = k
  · obtain ⟨i,ui,ci⟩ := hit
    let V : Region α := fun x => U x ∧ x ≠ i
    let E := anchor F (proj S D) V
    have ed : Incl E D :=
      (cl_le_iff F fd).mpr (fun x h => h.elim And.right (fun v => p.part x v.1))
    have fe : F E := hc _ ⟨D,fd,(cl_le_iff F fd).mp ed⟩
    have sk : Incl (proj S D) E := fun x h => extensive F _ x (Or.inl h)
    have oth : ∀ x, U x → x ≠ i → E x :=
      fun x h ne => extensive F _ x (Or.inr ⟨h,ne⟩)
    by_cases ei : E i
    · refine ⟨V,fun x h => p.inside x h.1,fun x h => p.part x h.1,?_,?_,?_⟩
      · refine incl_antisymm ed ?_
        have inc : Incl (anchor F (proj S D) U) E := by
          apply (cl_le_iff F fe).mpr
          intro x h
          rcases h with h|h
          · exact sk x h
          · by_cases xi : x = i
            · exact xi.symm ▸ ei
            · exact oth x h xi
        rw [p.span] at inc
        exact inc
      · intro x cx dx ex
        exact ⟨p.early x cx dx (by omega), fun e => (by subst x; omega)⟩
      · intro j hj late
        have ne : s.clock j ≠ s.clock i := fun h =>
          hj.2 (s.inject _ _ (p.inside _ hj.1) (p.inside _ ui) h)
        obtain ⟨Q,q⟩ := p.good j hj.1 (by omega)
        exact ⟨Q,q.closed,q.small,q.keep,q.miss,fun x h => q.others x h.1,q.earlier⟩
    · refine ⟨U,p.inside,p.part,p.span,fun x c d e => p.early x c d (by omega),?_⟩
      intro j uj late
      by_cases e : s.clock j = k
      · have ji := s.inject j i (p.inside j uj) (p.inside i ui) (e.trans ci.symm)
        subst j
        refine ⟨E,fe,ed,sk,ei,oth,?_⟩
        intro x cx dx before
        exact oth x (p.early x cx dx (by omega)) (fun e => (by subst x; omega))
      · exact p.good j uj (by omega)
  · refine ⟨U,p.inside,p.part,p.span,fun x c d e => p.early x c d (by omega),?_⟩
    intro i ui late
    have ne : s.clock i ≠ k := fun e => hit ⟨i,ui,e⟩
    exact p.good i ui (by omega)

theorem finish (hc : ClosedWhenGood F) (fd : F D)
    (p : Cut F s S D U k) : ∃ V, Cut F s S D V 0 := by
  induction k generalizing U with
  | zero => exact ⟨_,p⟩
  | succ k ih =>
    obtain ⟨V,q⟩ := drop_one hc fd p
    exact ih q

/-- Intersect all closed off-witnesses of all universal bits set to false. -/
def respond (F : Region α → Prop) (s : Schedule α) (S D U t : Region α) :
    Region α := fun x => D x ∧ ∀ i, U i → ¬ t i → ∀ E, Off F s S D U i E → E x

theorem closed_response (hc : ClosedWhenGood F) (fd : F D) (t : Region α) :
    F (respond F s S D U t) := by
  let R := respond F s S D U t
  have sub : Incl R D := fun _ h => h.1
  have fr : F (cl F R) := hc _ ⟨D,fd,sub⟩
  have eq : cl F R = R := by
    refine incl_antisymm ?_ (extensive F R)
    intro x hx
    refine ⟨hx _ fd sub,?_⟩
    intro i ui ti E e
    exact hx E e.closed (fun _ h => h.2 i ui ti E e)
  rw [eq] at fr
  exact fr

theorem respond_mono (t v : Region α) (x : α) (cx : s.coords x)
    (agree : ∀ i, U i → s.clock i ≤ s.clock x → (t i → v i)) :
    respond F s S D U t x → respond F s S D U v x := by
  intro h
  refine ⟨h.1,?_⟩
  intro i ui vi E e
  by_cases later : s.clock x < s.clock i
  · exact e.earlier x cx h.1 later
  · exact h.2 i ui (fun ti => vi (agree i ui (by omega) ti)) E e

theorem strat (hc : ClosedWhenGood F) (fd : F D) (p : Cut F s S D U 0) :
    Active F s S (proj S D) U := by
  refine ⟨⟨p.inside,respond F s S D U,closed_response hc fd,?_,?_,?_⟩⟩
  · intro t
    refine incl_antisymm (fun _ h => ⟨h.1,h.2.1⟩) ?_
    intro x h
    exact ⟨h.1,h.2,fun _ _ _ _ e => e.keep x h⟩
  · intro t i ui
    constructor
    · intro h
      obtain ⟨E,e⟩ := p.good i ui (Nat.zero_le _)
      exact Classical.byContradiction (fun nt => e.miss (h.2 i ui nt E e))
    · intro ti
      refine ⟨p.part i ui,?_⟩
      intro j uj nt E e
      exact e.others i ui (fun ij => nt (ij ▸ ti))
  · intro t v x cx agree
    exact ⟨respond_mono t v x cx (fun i u l => (agree i u l).mp),
           respond_mono v t x cx (fun i u l => (agree i u l).mpr)⟩

theorem realize (hc : ClosedWhenGood F) (fd : F D)
    (cover : ∀ x, S x ∨ s.coords x) :
    ∃ U, Active F s S (proj S D) U ∧ anchor F (proj S D) U = D := by
  obtain ⟨U,p⟩ := finish hc fd (start fd cover)
  exact ⟨U,strat hc fd p,p.span⟩

variable {P : List (Token α)} {L K : List (Region α)} {W : Region α}

/-- Every actual row has exactly one active token; any token came from an
actual row. Neither implication assumes a counting theorem. -/
theorem bijection (hc : ClosedWhenGood F) (cover : ∀ x, S x ∨ s.coords x) :
    F D ↔ ∃ p : Token α, Active F s S p.1 p.2 ∧ actual F p = D ∧
      ∀ q : Token α, Active F s S q.1 q.2 → actual F q = D → q = p := by
  constructor
  · intro fd
    obtain ⟨U,live,e⟩ := realize hc fd cover
    let p : Token α := (proj S D,U)
    have act : actual F p = D := e
    exact ⟨p,live,e,fun q hq eq => actual_injective (p := q) (q := p)
        hq live (eq.trans act.symm)⟩
  · rintro ⟨p,⟨g⟩,rfl,_⟩
    exact g.closed hc

structure Table (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (L : List (Region α)) (P : List (Token α)) : Prop where
  distinct : P.Nodup
  rows : P.map (actual F) = L
  exactTokens : ∀ p, p ∈ P ↔ Active F s S p.1 p.2

theorem list_witness (hc : ClosedWhenGood F) (cover : ∀ x, S x ∨ s.coords x)
    (nd : L.Nodup) (fl : ∀ D ∈ L, F D) :
    ∃ P : List (Token α), P.Nodup ∧ P.map (actual F) = L ∧
      ∀ p ∈ P, Active F s S p.1 p.2 := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons D L ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨T,nt,e,h⟩ := ih tail (fun Q q => fl Q (List.mem_cons_of_mem _ q))
    obtain ⟨p,live,ep,_⟩ := (bijection hc cover).mp (fl D (by simp))
    refine ⟨p::T,List.nodup_cons.mpr ⟨?_,nt⟩,?_,?_⟩
    · intro pin
      exact out (e ▸ List.mem_map.mpr ⟨p,pin,ep⟩)
    · rw [List.map_cons,e,ep]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | m
      · exact live
      · exact h q m

theorem table_exists (meets : InterClosed F) (cover : ∀ x, S x ∨ s.coords x)
    (nd : L.Nodup) (exactRows : ∀ D, D ∈ L ↔ F D) :
    ∃ P, Table F s S L P := by
  have hc := closed_of_finite_meets F meets L (fun D => (exactRows D).mpr)
  obtain ⟨P,np,e,h⟩ := list_witness hc cover nd (fun D => (exactRows D).mp)
  refine ⟨P,np,e,fun q => ⟨h q,?_⟩⟩
  rintro ⟨g⟩
  have qin : actual F q ∈ L := (exactRows _).mpr (g.closed hc)
  rw [← e] at qin
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp qin
  have pq : p = q := actual_injective (h p hp) ⟨g⟩ eq
  exact pq ▸ hp

theorem Table.traces (t : Table F s S L P) :
    L.map (proj S) = P.map Prod.fst := by
  rw [← t.rows,List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨g⟩ := (t.exactTokens p).mp hp
  exact g.anchored

/-- One copy of each nonempty layer index is enough. -/
theorem keys (P : List (Token α)) :
    ∃ K : List (Region α), K.Nodup ∧ ∀ U, U ∈ K ↔ ∃ W, (W,U) ∈ P := by
  induction P with
  | nil => exact ⟨[],by simp⟩
  | cons p P ih =>
    obtain ⟨K,nd,e⟩ := ih
    by_cases seen : p.2 ∈ K
    · refine ⟨K,nd,?_⟩
      intro U
      constructor
      · intro uk
        obtain ⟨W,h⟩ := (e U).mp uk
        exact ⟨W,List.mem_cons_of_mem _ h⟩
      · rintro ⟨W,h⟩
        rcases List.mem_cons.mp h with eq | m
        · exact (show p.2 = U from (congrArg Prod.snd eq).symm) ▸ seen
        · exact (e U).mpr ⟨W,m⟩
    · refine ⟨p.2::K,List.nodup_cons.mpr ⟨seen,nd⟩,?_⟩
      intro U
      constructor
      · intro uk
        rcases List.mem_cons.mp uk with eq | m
        · exact ⟨p.1,List.mem_cons.mpr (Or.inl (Prod.ext rfl eq))⟩
        · obtain ⟨W,h⟩ := (e U).mp m
          exact ⟨W,List.mem_cons_of_mem _ h⟩
      · rintro ⟨W,h⟩
        rcases List.mem_cons.mp h with eq | m
        · exact List.mem_cons.mpr (Or.inl (congrArg Prod.snd eq))
        · exact List.mem_cons_of_mem _ ((e U).mpr ⟨W,m⟩)

def layer (P : List (Token α)) (U : Region α) : List (Region α) :=
  (P.filter (fun p => decide (p.2 = U))).map Prod.fst

theorem mem_layer : W ∈ layer P U ↔ (W,U) ∈ P := by
  constructor
  · intro h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp h
    obtain ⟨m,b⟩ := List.mem_filter.mp hp
    have eq : p = (W,U) := Prod.ext e (of_decide_eq_true b)
    exact eq ▸ m
  · intro h
    exact List.mem_map.mpr ⟨(W,U),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

theorem layer_nd (np : P.Nodup) (U : Region α) : (layer P U).Nodup := by
  induction P with
  | nil => simp [layer]
  | cons p P ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp np
    by_cases e : p.2 = U
    · have eq : layer (p::P) U = p.1 :: layer P U := by simp [layer,e]
      rw [eq,List.nodup_cons]
      refine ⟨?_,ih tail⟩
      intro h
      exact out ((show (p.1,U) = p from Prod.ext rfl e.symm) ▸ mem_layer.mp h)
    · have eq : layer (p::P) U = layer P U := by simp [layer,e]
      rw [eq]
      exact ih tail

def total (f : Region α → Int) (H : List (Region α)) := (H.map f).sum
def layered (f : Region α → Int) (P : List (Token α)) (K : List (Region α)) :=
  (K.map fun U => total f (layer P U)).sum

theorem split_one (f : Region α → Int) (p : Token α) (nd : K.Nodup) :
    layered f (p::P) K = (if p.2 ∈ K then f p.1 else 0) + layered f P K := by
  induction K with
  | nil => simp [layered]
  | cons U K ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have cons (T : List (Token α)) :
        layered f T (U::K) = total f (layer T U) + layered f T K := by simp [layered]
    rw [cons,cons,ih tail]
    by_cases e : p.2 = U
    · have eq : layer (p::P) U = p.1 :: layer P U := by simp [layer,e]
      rw [eq]
      simp [total,e,out]
      omega
    · have eq : layer (p::P) U = layer P U := by simp [layer,e]
      rw [eq]
      simp [e]
      omega

theorem split_total (f : Region α → Int) (nd : K.Nodup)
    (all : ∀ p ∈ P, p.2 ∈ K) :
    layered f P K = total f (P.map Prod.fst) := by
  induction P with
  | nil =>
    induction K with
    | nil => simp [total,layered]
    | cons U K ih =>
      obtain ⟨_,tail⟩ := List.nodup_cons.mp nd
      have q := ih tail (by simp)
      change layered f [] K = total f [] at q
      rw [show layered f [] (U::K) = total f (layer [] U) + layered f [] K by simp [layered],q]
      simp [layer,total]
  | cons p P ih =>
    rw [split_one f p nd, ite_eq_left (all p (by simp)), ih (fun q h => all q (List.mem_cons_of_mem _ h))]
    simp [total]

/-- Exact, node-by-node image of the true row list and its weighted
    regrouping into distinct signatures at each universal set. -/
theorem exact_layers (meets : InterClosed F) (cover : ∀ x, S x ∨ s.coords x)
    (nd : L.Nodup) (exactRows : ∀ D, D ∈ L ↔ F D) :
    ∃ (P : List (Token α)) (K : List (Region α)), Table F s S L P ∧ K.Nodup ∧
      (∀ U, U ∈ K ↔ ∃ W, Active F s S W U) ∧
      (∀ U, (layer P U).Nodup ∧ ∀ W, W ∈ layer P U ↔ Active F s S W U) ∧
      (∀ f : Region α → Int, total f (L.map (proj S)) = layered f P K) := by
  obtain ⟨P,t⟩ := table_exists meets cover nd exactRows
  obtain ⟨K,nk,ek⟩ := keys P
  refine ⟨P,K,t,nk,?_,?_,?_⟩
  · intro U
    rw [ek]
    exact exists_congr (fun W => t.exactTokens (W,U))
  · intro U
    exact ⟨layer_nd t.distinct U,fun W => mem_layer.trans (t.exactTokens (W,U))⟩
  · intro f
    rw [t.traces]
    exact (split_total f nk (fun p h => (ek _).mpr ⟨p.1,h⟩)).symm

/-- Actual layers are intersection closed. -/
theorem active_meet (meets : InterClosed F)
    (p : Active F s S W U) (q : Active F s S V U) :
    Active F s S (proj W V) U := by
  obtain ⟨g⟩ := p
  obtain ⟨h⟩ := q
  refine ⟨⟨g.inside,fun t => proj (g.run t) (h.run t),?_,?_,?_,?_⟩⟩
  · exact fun t => meets _ _ (g.real t) (h.real t)
  · intro t
    refine Eq.trans (b := proj (proj S (g.run t)) (proj S (h.run t))) ?_ (by rw [g.trace,h.trace])
    funext x
    apply propext
    exact ⟨fun a => ⟨⟨a.1,a.2.1⟩,a.1,a.2.2⟩,fun a => ⟨a.1.1,a.1.2,a.2.2⟩⟩
  · intro t x ux
    exact ⟨fun a => (g.bit t x ux).mp a.1,
      fun a => ⟨(g.bit t x ux).mpr a,(h.bit t x ux).mpr a⟩⟩
  · intro t v x cx e
    exact and_congr (g.causal t v x cx e) (h.causal t v x cx e)

theorem forced_trace (p : Active F s S W U) (z : Incl V W) :
    Incl (proj S (anchor F V U)) W := by
  obtain ⟨g⟩ := p
  intro x h
  have hw : (g.run ones) x := h.2 _ (g.real ones) (by
    intro y hy
    exact hy.elim (fun v => g.contains ones y (z y v))
      (fun u => (g.bit ones y u).mpr trivial))
  exact g.trace ones ▸ (show proj S (g.run ones) x from ⟨h.1,hw⟩)

/-- In a nonempty layer, put V empty to get the minimum trace. Put
    V={i} to get the least trace among all traces containing i. -/
theorem least_trace (hc : ClosedWhenGood F) (meets : InterClosed F)
    (p : Active F s S W U) (z : Incl V W) :
    Active F s S (proj S (anchor F V U)) U ∧ Incl V (proj S (anchor F V U)) ∧
      ∀ Y, Active F s S Y U → Incl V Y → Incl (proj S (anchor F V U)) Y := by
  have sub := forced_trace p z
  obtain ⟨g⟩ := p
  have gen : Incl (fun x => V x ∨ U x) (g.run ones) :=
    fun x h => h.elim (fun v => g.contains ones x (z x v)) (fun u => (g.bit ones x u).mpr trivial)
  have fd : F (anchor F V U) := hc _ ⟨_,g.real ones,gen⟩
  have ws : Incl W S := by
    intro x h
    have y : proj S (g.run ones) x := (g.trace ones).symm ▸ h
    exact y.1
  have eq : proj W (anchor F V U) = proj S (anchor F V U) :=
    incl_antisymm (fun x h => ⟨ws x h.1,h.2⟩) (fun x h => ⟨sub x h,h.2⟩)
  have a := g.restrict meets fd (fun x h => extensive F _ x (Or.inr h))
  rw [eq] at a
  exact ⟨a,fun x h => ⟨ws x (z x h),extensive F _ x (Or.inl h)⟩,
    fun _ y inc => forced_trace y inc⟩

theorem empty_index : Active F s S W zero ↔ ∃ D, F D ∧ proj S D = W := by
  constructor
  · rintro ⟨g⟩
    exact ⟨_,g.real ones,g.trace ones⟩
  · rintro ⟨D,fd,e⟩
    exact ⟨⟨fun _ h => False.elim h,fun _ => D,fun _ => fd,
      fun _ => e,fun _ _ h => False.elim h,fun _ _ _ _ _ => Iff.rfl⟩⟩

/-- The empty trace of a single exterior toggle. It suffices to have a
    witness that contains i, no retained label, and no earlier exterior. -/
theorem empty_single (bot : F zero) (fd : F D) (di : D i) (ci : s.coords i)
    (outside : ∀ x, S x → ¬ D x)
    (late : ∀ x, s.coords x → D x → s.clock i ≤ s.clock x) :
    Active F s S zero (labels [i]) := by
  let answer : Region α → Region α := fun t x => t i ∧ D x
  have closed : ∀ t, F (answer t) := by
    intro t
    by_cases h : t i
    · have eq : answer t = D := funext fun x => propext ⟨And.right,fun d => ⟨h,d⟩⟩
      rw [eq]
      exact fd
    · have eq : answer t = zero := funext fun x =>
        propext ⟨fun a => h a.1,fun n => False.elim n⟩
      rw [eq]
      exact bot
  refine ⟨⟨?_,answer,closed,?_,?_,?_⟩⟩
  · intro x hx
    have xi : x = i := by simpa [labels] using hx
    exact xi.symm ▸ ci
  · intro t
    exact funext fun x => propext ⟨fun a => outside x a.1 a.2.2,fun n => False.elim n⟩
  · intro t x hx
    have xi : x = i := by simpa [labels] using hx
    subst x
    exact ⟨And.left,fun y => ⟨y,di⟩⟩
  · intro t v x cx agr
    have self : labels [i] i := by simp [labels]
    exact ⟨fun h => ⟨(agr _ self (late x cx h.2)).mp h.1,h.2⟩,
      fun h => ⟨(agr _ self (late x cx h.2)).mpr h.1,h.2⟩⟩

#print axioms realize
#print axioms bijection
#print axioms table_exists
#print axioms exact_layers
#print axioms active_meet
#print axioms least_trace
#print axioms empty_index
#print axioms empty_single

end
end H7OrderedBasis

