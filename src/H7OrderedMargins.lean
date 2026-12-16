import H7OrderedBasis

/-! A concrete terminal-first schedule, the exact column-margin identity
and the eight-unit leaf allowance, on the original list of closed rows. -/
namespace H7OrderedMargins
open FranklGenerators H7RankCap H7Branches H7Ordered H7OrderedBasis Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {S D : Region α} {L K : List (Region α)} {P : List (Token α)}
variable {G I : List α} {x y h b : α}

def sing (F : Region α → Prop) (x : α) := cl F (labels [x])
def Terminal (F : Region α → Prop) (x : α) := ∀ y, sing F y x → x = y
def First (F : Region α → Prop) (s : Schedule α) (S : Region α) :=
  (∀ x, s.coords x ↔ ¬ S x) ∧
  ∀ x y, Terminal F x → ¬ Terminal F y → s.clock x < s.clock y

theorem schedule_exists (F : Region α → Prop) (S : Region α)
    (all : ∀ x, x ∈ G) : ∃ s, First F s S := by
  let clock : α → Nat := fun x =>
    if Terminal F x then G.idxOf x else G.length + G.idxOf x
  have before (x : α) : G.idxOf x < G.length := List.idxOf_lt_length_of_mem (all x)
  have inj : ∀ x y, clock x = clock y → x = y := by
    intro x y e
    have ix := before x
    have iy := before y
    have eq : G.idxOf x = G.idxOf y := by
      unfold clock at e
      split at e <;> split at e <;> omega
    have h : G[G.idxOf x]? = G[G.idxOf y]? := by rw [eq]
    rw [List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,
      List.getElem_idxOf ix,List.getElem_idxOf iy] at h
    exact Option.some.inj h
  have bound : ∀ x, clock x < 2 * G.length := by
    intro x
    have := before x
    unfold clock
    split <;> omega
  refine ⟨⟨fun x => ¬ S x,clock,2*G.length,fun x y _ _ => inj x y,
      fun x _ => bound x⟩,fun _ => Iff.rfl,?_⟩
  intro x y term nonterm
  change clock x < clock y
  simp only [clock,term,nonterm,ite_true,ite_false]
  have := before x
  omega

theorem First.cover (t : First F s S) : ∀ x, S x ∨ s.coords x := by
  intro x
  by_cases h : S x
  · exact Or.inl h
  · exact Or.inr ((t.1 x).mpr h)

theorem single_self (F : Region α → Prop) (x : α) : sing F x x :=
  extensive F (labels [x]) x (by simp [labels])

theorem force (fd : F D) (dx : D x) : Incl (sing F x) D :=
  (cl_le_iff F fd).mpr (by
    intro z hz
    have eq : z = x := by simpa [labels] using hz
    exact eq.symm ▸ dx)

theorem terminal_single (t : First F s S) (bot : F zero) (closed : F (sing F h))
    (terms : ∀ x, S x → Terminal F x) (outside : ¬ S h)
    (stars : ∀ x y, sing F x y → y ≠ x → Terminal F x) :
    Active F s S zero (labels [h]) := by
  apply empty_single bot closed (single_self F h) ((t.1 h).mpr outside)
  · intro x sx hx
    exact outside ((terms _ sx h hx) ▸ sx)
  · intro x _ hx
    by_cases e : x = h
    · subst x
      exact Nat.le_refl _
    · exact Nat.le_of_lt (t.2 h x (stars h x hx e) (fun tx => e (tx h hx)))

def containing (L : List (Region α)) (x : α) := L.filter fun D => decide (D x)
def margin (L : List (Region α)) (x : α) : Int :=
  2 * ((containing L x).length : Int) - L.length
def Weak (L : List (Region α)) := ∀ x : α, L.length ≤ 2 * (containing L x).length

theorem mem_containing : D ∈ containing L x ↔ D ∈ L ∧ D x := by
  simp [containing]
theorem Weak.nonneg (h : Weak L) (x : α) : 0 ≤ margin L x := by
  unfold margin
  have := h x
  omega

abbrev Coins (α : Type u) := List (α × Nat)
def price : Coins α → Region α → Int
  | [], _ => 0
  | (x,k)::T, W => (if W x then (k:Int) else -(k:Int)) + price T W

def revenue (L : List (Region α)) : Coins α → Int
  | [] => 0
  | (x,k)::T => (k:Int)*margin L x + revenue L T

theorem total_plus (f g : Region α → Int) (H : List (Region α)) :
    total (fun W => f W + g W) H = total f H + total g H := by
  induction H with
  | nil => simp [total]
  | cons W H ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem total_zero (H : List (Region α)) :
    total (fun _ => 0) H = 0 := by
  induction H with
  | nil => simp [total]
  | cons W H ih =>
    unfold total at *
    simp [ih]

theorem total_column (sx : S x) (L : List (Region α)) (k : Nat) :
    total (fun W => if W x then (k:Int) else -(k:Int)) (L.map (proj S)) =
    (k:Int) * margin L x := by
  induction L with
  | nil => simp [total,margin,containing]
  | cons D L ih =>
    unfold total at *
    rw [List.map_cons,List.map_cons,List.sum_cons,ih]
    by_cases dx : D x
    · have step : margin (D::L) x = margin L x + 1 := by
        simp [margin,containing,dx]
        omega
      simp [proj,sx,dx,step,Int.mul_add]
      omega
    · have step : margin (D::L) x = margin L x - 1 := by
        simp [margin,containing,dx]
        omega
      simp [proj,sx,dx,step,Int.mul_sub]
      omega

theorem columns (L : List (Region α)) (C : Coins α)
    (inside : ∀ p ∈ C, S p.1) :
    total (price C) (L.map (proj S)) = revenue L C := by
  induction C with
  | nil =>
    change total (fun _ => 0) _ = 0
    exact total_zero _
  | cons p C ih =>
    obtain ⟨x,k⟩ := p
    change total (fun W => (if W x then (k:Int) else -(k:Int)) + price C W) _ =
      (k:Int)*margin L x + revenue L C
    have sx : S x := inside (x,k) (by simp)
    rw [total_plus,total_column sx,ih (fun p h => inside p (List.mem_cons_of_mem _ h))]

theorem revenue_nonneg (h : Weak L) (C : Coins α) : 0 ≤ revenue L C := by
  induction C with
  | nil => exact Int.le_refl _
  | cons p C ih =>
    obtain ⟨x,k⟩ := p
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (h.nonneg x)) ih

structure Family (F : Region α → Prop) (L : List (Region α)) : Prop where
  exactRows : ∀ D, D ∈ L ↔ F D
  nd : L.Nodup
  weak : Weak L
  singles : ∀ x, F (sing F x)
  meets : InterClosed F

def Successors (F : Region α → Prop) (b : α) (I : List α) :=
  I.Nodup ∧ ∀ h ∈ I, h ≠ b ∧ Terminal F h ∧ sing F h b

theorem sing_nd (ok : Successors F b I) : (I.map (sing F)).Nodup := by
  induction I with
  | nil => simp
  | cons h I ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp ok.1
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih ⟨tail,fun x m => ok.2 x (List.mem_cons_of_mem _ m)⟩⟩
    intro bad
    obtain ⟨z,hz,e⟩ := List.mem_map.mp bad
    have th := (ok.2 h (by simp)).2.1
    have eq : h = z := th z (e.symm ▸ single_self F h)
    exact out (eq.symm ▸ hz)

theorem reserve (f : Family F L) (ok : Successors F b I) :
    2 * (I.length : Int) ≤ margin L b := by
  cases I with
  | nil => simpa using f.weak.nonneg b
  | cons h I =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp ok.1
    obtain ⟨hb,th,forceb⟩ := ok.2 h (by simp)
    have rest : Successors F b I := ⟨tail,fun x m => ok.2 x (List.mem_cons_of_mem _ m)⟩
    let extra := sing F b :: I.map (sing F)
    have distinct : extra.Nodup := by
      refine List.nodup_cons.mpr ⟨?_,sing_nd rest⟩
      intro m
      obtain ⟨x,hx,e⟩ := List.mem_map.mp m
      obtain ⟨xb,tx,_⟩ := rest.2 x hx
      exact xb (tx b (e ▸ single_self F x))
    have facts : ∀ E ∈ extra, F E ∧ E b ∧ ¬ E h := by
      intro E he
      rcases List.mem_cons.mp he with eq | mem
      · subst E
        exact ⟨f.singles b,single_self F b,fun h' => hb (th b h')⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        exact ⟨f.singles x,(rest.2 x hx).2.2,fun t => out ((th x t).symm ▸ hx)⟩
    have nd : (extra ++ containing L h).Nodup := by
      refine List.nodup_append.mpr ⟨distinct,List.Nodup.sublist List.filter_sublist f.nd,?_⟩
      intro E he Q hq eq
      subst Q
      exact (facts E he).2.2 (mem_containing.mp hq).2
    have subset : extra ++ containing L h ⊆ containing L b := by
      intro E he
      apply mem_containing.mpr
      rcases List.mem_append.mp he with he | he
      · exact ⟨(f.exactRows E).mpr (facts E he).1,(facts E he).2.1⟩
      · obtain ⟨m,eh⟩ := mem_containing.mp he
        exact ⟨m,force ((f.exactRows E).mp m) eh b forceb⟩
    have count := nd.length_le_of_subset subset
    simp only [List.length_append,extra,List.length_cons,List.length_map] at count
    have weak := f.weak h
    unfold margin
    rw [List.length_cons]
    omega

/-- A nonempty single layer whose least trace is {b} supplies an actual
successor of b. This derives the premise of reserve from the star property
and the real single layer, not from a stipulated payment map. -/
def SingleMin (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (b h : α) : Prop :=
  Active F s S (labels [b]) (labels [h]) ∧
  ∀ W, Active F s S W (labels [h]) → W b

def Stars (F : Region α → Prop) :=
  ∀ x y, sing F x y → y ≠ x → Terminal F x

theorem successor_of_single (f : Family F L) (stars : Stars F) (first : First F s S)
    (p : SingleMin F s S b h) : h ≠ b ∧ Terminal F h ∧ sing F h b := by
  obtain ⟨g⟩ := p.1
  have inside : s.coords h := g.inside h (by simp [labels])
  have kept : S b := by
    have t : proj S (g.run ones) b := (g.trace ones).symm ▸ (show labels [b] b by simp [labels])
    exact t.1
  have ne : h ≠ b := fun e => (first.1 h).mp inside (e.symm ▸ kept)
  have restricted := g.restrict f.meets (f.singles h) (extensive _ _)
  have forceb : sing F h b := (p.2 _ restricted).2
  exact ⟨ne,stars h b forceb ne.symm,forceb⟩

theorem single_allowance (f : Family F L) (stars : Stars F) (first : First F s S)
    (nd : I.Nodup) (live : ∀ h ∈ I, SingleMin F s S b h) :
    2 * (I.length : Int) ≤ margin L b :=
  reserve f ⟨nd,fun h hh => successor_of_single f stars first (live h hh)⟩

def seven (p a x y u v w : α) : Coins α :=
  [(p,5),(a,4),(x,5),(y,5),(u,4),(v,4),(w,4)]

/-- Actual seven-letter prices: 5,4,... denote half-weights since
the signed column gives +k on presence and -k on absence. -/
theorem price_seven (p a x y u v w : α) (D : Region α) :
    price (seven p a x y u v w) D =
       (if D p then 10 else 0) + (if D a then 8 else 0)
     + (if D x then 10 else 0) + (if D y then 10 else 0)
     + (if D u then 8 else 0) + (if D v then 8 else 0)
     + (if D w then 8 else 0) - 31 := by
  have twice (z : α) (k : Nat) :
      (if D z then (k:Int) else -(k:Int)) = (if D z then 2*(k:Int) else 0) - k := by
    split <;> omega
  have cleanup (P A X Y U V W : Int) :
      (P-5)+((A-4)+((X-5)+((Y-5)+((U-4)+((V-4)+((W-4)+0)))))) =
        P+A+X+Y+U+V+W-31 := by omega
  simp only [seven,price,twice]
  exact cleanup (if D p then 10 else 0) (if D a then 8 else 0)
    (if D x then 10 else 0) (if D y then 10 else 0)
    (if D u then 8 else 0) (if D v then 8 else 0) (if D w then 8 else 0)

theorem seven_lower {p a x y u v w : α} {I J R : List α}
    (f : Family F L) (stars : Stars F) (first : First F s S)
    (ni : I.Nodup) (nj : J.Nodup) (nr : R.Nodup)
    (li : ∀ h ∈ I, SingleMin F s S u h)
    (lj : ∀ h ∈ J, SingleMin F s S v h)
    (lr : ∀ h ∈ R, SingleMin F s S w h) :
    8 * ((I.length:Int) + J.length + R.length) ≤ revenue L (seven p a x y u v w) := by
  have hu := single_allowance f stars first ni li
  have hv := single_allowance f stars first nj lj
  have hw := single_allowance f stars first nr lr
  have hp := f.weak.nonneg p
  have ha := f.weak.nonneg a
  have hx := f.weak.nonneg x
  have hy := f.weak.nonneg y
  simp only [seven,revenue]
  omega

def singlesAt (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (b : α) (G : List α) :=
  G.filter fun h => decide (SingleMin F s S b h)

def Marks (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (b : α) (U : Region α) :=
  ∃ h, U = labels [h] ∧ SingleMin F s S b h

def countAt (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (b : α) (K : List (Region α)) :=
  K.filter fun U => decide (Marks F s S b U)

theorem countAt_bound (nd : K.Nodup) (all : ∀ x, x ∈ G) :
    (countAt F s S b K).length ≤ (singlesAt F s S b G).length := by
  have unique : (countAt F s S b K).Nodup := nd.sublist List.filter_sublist
  have sub : countAt F s S b K ⊆ (singlesAt F s S b G).map (fun h => labels [h]) := by
    intro U hu
    have m : Marks F s S b U := of_decide_eq_true (List.mem_filter.mp hu).2
    obtain ⟨h,eq,live⟩ := m
    exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨all h,decide_eq_true live⟩,eq.symm⟩
  have h := unique.length_le_of_subset sub
  rw [List.length_map] at h
  exact h

theorem countAt_margin (f : Family F L) (stars : Stars F) (first : First F s S)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (nk : K.Nodup) (b : α) :
    2 * ((countAt F s S b K).length:Int) ≤ margin L b := by
  have nd : (singlesAt F s S b G).Nodup := ng.sublist List.filter_sublist
  have live : ∀ h ∈ singlesAt F s S b G, SingleMin F s S b h :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have low := single_allowance f stars first nd live
  have high := countAt_bound (F:=F) (s:=s) (S:=S) (b:=b) nk all
  omega

def bonus (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (b : α) (U : Region α) : Int := if Marks F s S b U then 8 else 0

def lossBound (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (u v w : α) (U : Region α) : Int :=
  bonus F s S u U + bonus F s S v U + bonus F s S w U -
    (if U = zero then 1 else 0)

theorem count_cons (F : Region α → Prop) (s : Schedule α) (S : Region α)
    (b : α) (U : Region α) (K : List (Region α)) :
    8 * ((countAt F s S b (U::K)).length:Int) =
      bonus F s S b U + 8 * ((countAt F s S b K).length:Int) := by
  by_cases h : Marks F s S b U
  · simp [countAt,bonus,h]
    omega
  · simp [countAt,bonus,h]

theorem paid_upper {f : Region α → Int} {u v w : α}
    (all : ∀ U ∈ K, total f (layer P U) ≤ lossBound F s S u v w U) :
    layered f P K ≤ 8 * ((countAt F s S u K).length:Int) +
       8 * ((countAt F s S v K).length:Int) + 8 * ((countAt F s S w K).length:Int) -
       (if zero ∈ K then 1 else 0) := by
  induction K with
  | nil => simp [layered,countAt]
  | cons U K ih =>
    have upper := all U (by simp)
    have tail := ih (fun x h => all x (List.mem_cons_of_mem _ h))
    rw [show layered f P (U::K) = total f (layer P U) + layered f P K by simp [layered],
        count_cons,count_cons,count_cons]
    unfold lossBound at upper
    by_cases e : U = zero
    · subst U
      simp only [List.mem_cons,true_or,ite_true] at upper ⊢
      split at tail <;> omega
    · simp only [List.mem_cons,Ne.symm e,false_or,e,ite_false] at upper ⊢
      omega

/-- Exact interface for the seven-letter cubic contradiction. The local
geometric score estimate remains an explicit premise, but all enumeration,
the column surplus and the layer regrouping are proved from real rows. -/
theorem forbid_seven {p a x y u v w : α}
    (f : Family F L) (bot : F zero) (stars : Stars F)
    (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (inside : ∀ z ∈ seven p a x y u v w, S z.1)
    (upper : ∀ (s : Schedule α), First F s S → ∀ (U : Region α)
        (H : List (Region α)), H.Nodup →
        (∀ W, W ∈ H ↔ Active F s S W U) → H ≠ [] →
        total (price (seven p a x y u v w)) H ≤ lossBound F s S u v w U) :
    False := by
  obtain ⟨s,t⟩ := schedule_exists F S all
  obtain ⟨P,K,_,nk,keys,groups,identity⟩ := exact_layers f.meets t.cover f.nd f.exactRows
  have zeroIn : zero ∈ K :=
    (keys _).mpr ⟨proj S zero, empty_index.mpr ⟨zero,bot,rfl⟩⟩
  have localBound : ∀ U ∈ K, total (price (seven p a x y u v w)) (layer P U) ≤
      lossBound F s S u v w U := by
    intro U uk
    apply upper s t U _ (groups U).1 (groups U).2
    obtain ⟨W,hw⟩ := (keys U).mp uk
    have present := ((groups U).2 W).mpr hw
    exact fun e => (List.not_mem_nil (e ▸ present))
  have top := paid_upper localBound
  rw [← identity,columns L _ inside,ite_eq_left zeroIn] at top
  have hu := countAt_margin f stars t ng all nk u
  have hv := countAt_margin f stars t ng all nk v
  have hw := countAt_margin f stars t ng all nk w
  have hp := f.weak.nonneg p
  have ha := f.weak.nonneg a
  have hx := f.weak.nonneg x
  have hy := f.weak.nonneg y
  simp only [seven,revenue] at top
  omega

#print axioms schedule_exists
#print axioms terminal_single
#print axioms columns
#print axioms reserve
#print axioms successor_of_single
#print axioms seven_lower
#print axioms paid_upper
#print axioms forbid_seven
end
end H7OrderedMargins

