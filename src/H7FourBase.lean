import H7MaskNormalize
import H7MaskAssembly

/-! Ordered four-terminal comparison. Signed columns have unit price, so a
four-bit trace of size s earns 2*s-4. The ordered argument works on the
actual omission family with full multiplicities grouped by toggle index. -/
namespace H7FourBase
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize Classical
noncomputable section
universe u

structure Quad (α : Type u) where
  p : α
  i : α
  j : α
  h : α
  nd : [p,i,j,h].Nodup

variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {Q : Quad α}
variable {D E U W V : Region α} {H L K : List (Region α)} {P : List (Token α)}
variable {G J : List α} {x y b : α} {r : Nat}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

def S (Q : Quad α) := labels [Q.p,Q.i,Q.j,Q.h]
def coins4 (Q : Quad α) : Coins α := [(Q.p,1),(Q.i,1),(Q.j,1),(Q.h,1)]
def Exact4 (F : Region α → Prop) (s : Schedule α) (Q : Quad α)
    (U : Region α) (H : List (Region α)) : Prop :=
  H.Nodup ∧ H ≠ [] ∧ ∀ W, W ∈ H ↔ Active F s (S Q) W U

def tag (Q : Quad α) (W : Region α) : Nat := encode [Q.p,Q.i,Q.j,Q.h] W
def earn (t : Nat) : Nat :=
  if t == 15 then 4 else if [7,11,13,14].contains t then 2 else 0
def burn (t : Nat) : Nat :=
  if t == 0 then 4 else if [1,2,4,8].contains t then 2 else 0
def sum4 (Q : Quad α) (H : List (Region α)) := total (price (coins4 Q)) H

theorem supported4 (act : Active F s (S Q) W U) : Incl W (S Q) := by
  obtain ⟨st⟩ := act
  intro x hx
  have z : proj (S Q) (st.run ones) x := (st.trace ones).symm ▸ hx
  exact z.1

theorem tag_bound (Q : Quad α) (W : Region α) : tag Q W < 16 :=
  encode_lt [Q.p,Q.i,Q.j,Q.h] W

theorem tag_nat (Q : Quad α) (W : Region α) :
    tag Q W = bit W Q.p + 2*bit W Q.i + 4*bit W Q.j + 8*bit W Q.h := by
  simp only [tag,encode]
  omega

theorem tag_eq (w : Incl W (S Q)) (v : Incl V (S Q)) (eq : tag Q W = tag Q V) : W = V := by
  have same := (encode_agree [Q.p,Q.i,Q.j,Q.h]).mp eq
  exact incl_antisymm (fun x a => (same _ (w x a)).mp a) (fun x a => (same _ (v x a)).mpr a)

theorem tag_nd (nd : H.Nodup) (supp : ∀ W ∈ H, Incl W (S Q)) :
    (H.map (tag Q)).Nodup := by
  induction H with
  | nil => simp
  | cons D H ih =>
    obtain ⟨d,nd'⟩ := List.nodup_cons.mp nd
    have ss := fun W h => supp W (List.mem_cons_of_mem D h)
    refine List.nodup_cons.mpr ⟨?_,ih nd' ss⟩
    intro m
    obtain ⟨W,mw,e⟩ := List.mem_map.mp m
    exact d ((tag_eq (ss W mw) (supp D (by simp)) e) ▸ mw)

theorem score_tag (Q : Quad α) (W : Region α) :
    price (coins4 Q) W = (earn (tag Q W):Int) - burn (tag Q W) := by
  rw [tag_nat]
  by_cases p : W Q.p <;> by_cases i : W Q.i <;>
    by_cases j : W Q.j <;> by_cases h : W Q.h <;>
    simp only [coins4,price,bit,p,i,j,h,ite_true,ite_false,decide_true,decide_false] <;> decide

theorem score_sum (Q : Quad α) (H : List (Region α)) :
    sum4 Q H = (H7Trace.total earn (H.map (tag Q)):Int) - H7Trace.total burn (H.map (tag Q)) := by
  induction H with
  | nil => simp [sum4,total,H7Trace.total]
  | cons W H ih =>
    unfold sum4 total at *
    rw [List.map_cons,List.sum_cons,score_tag,ih,List.map_cons,H7Trace.total,H7Trace.total]
    omega

theorem budget (ex : Exact4 F s Q U H) (pay cost : List Nat)
    (pos : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ pay) (nc : cost.Nodup)
    (req : ∀ c ∈ cost, c ∈ H.map (tag Q)) :
    sum4 Q H ≤ (H7Trace.total earn pay:Int) - H7Trace.total burn cost := by
  have nd := tag_nd ex.1 (fun W w => supported4 ((ex.2.2 W).mp w))
  have upper : H7Trace.total earn (H.map (tag Q)) ≤ H7Trace.total earn pay := by
    apply H7Trace.total_le _ nd
    intro t ht
    obtain ⟨W,m,rfl⟩ := List.mem_map.mp ht
    exact pos W m
  have lower : H7Trace.total burn cost ≤ H7Trace.total burn (H.map (tag Q)) :=
    H7Trace.total_le _ nc (fun c h _ => req c h)
  rw [score_sum]
  omega

theorem positive_tag (t : Nat) (e : 0 < earn t) : t ∈ [7,11,13,14,15] := by
  unfold earn at e
  split at e
  · rename_i eq
    simp [beq_iff_eq.mp eq]
  · split at e
    · rename_i m
      have h := List.contains_iff_mem.mp m
      simp at h ⊢
      grind
    · omega

theorem four_cases (Q : Quad α) (W : Region α) (e : 0 < earn (tag Q W)) :
    (W Q.p ∧ W Q.i ∧ W Q.j) ∨ (W Q.p ∧ ¬W Q.i ∧ W Q.j ∧ W Q.h ∧ tag Q W = 13) ∨
    (W Q.p ∧ W Q.i ∧ W Q.h) ∨ (¬ W Q.p ∧ W Q.i ∧ W Q.j ∧ W Q.h ∧ tag Q W = 14) := by
  rw [tag_nat] at e ⊢
  by_cases p : W Q.p <;> by_cases i : W Q.i <;> by_cases j : W Q.j <;> by_cases h : W Q.h <;>
    simp [bit,p,i,j,h] at e ⊢ <;> exact False.elim (by revert e; decide)

theorem low_tag (Q : Quad α) (W : Region α) (np : ¬ W Q.p)
    (ij : W Q.i → ¬ W Q.j) (ih : W Q.i → ¬ W Q.h) (jh : W Q.j → ¬ W Q.h) :
    2 ≤ burn (tag Q W) := by
  rw [tag_nat,bit0 _ _ np]
  by_cases i : W Q.i
  · rw [bit1 _ _ i,bit0 _ _ (ij i),bit0 _ _ (ih i)]
    decide
  by_cases j : W Q.j
  · rw [bit0 _ _ i,bit1 _ _ j,bit0 _ _ (jh j)]
    decide
  by_cases h : W Q.h
  · rw [bit0 _ _ i,bit0 _ _ j,bit1 _ _ h]
    decide
  · rw [bit0 _ _ i,bit0 _ _ j,bit0 _ _ h]
    decide

theorem tag11 (Q : Quad α) (W : Region α) (eq : tag Q W = 11) :
    W Q.p ∧ W Q.i ∧ ¬W Q.j ∧ W Q.h := by
  rw [tag_nat] at eq
  by_cases p : W Q.p <;> by_cases i : W Q.i <;>
    by_cases j : W Q.j <;> by_cases h : W Q.h <;>
    simp [bit,p,i,j,h] at eq ⊢

theorem tag_zero (Q : Quad α) : tag Q zero = 0 := by
  rw [tag_nat,bit0 zero Q.p id,bit0 zero Q.i id,bit0 zero Q.j id,bit0 zero Q.h id]

theorem tag_rows (ex : Exact4 F s Q zero H) (fd : F D) : tag Q D ∈ H.map (tag Q) := by
  refine List.mem_map.mpr ⟨proj (S Q) D,(ex.2.2 _).mpr (empty_index.mpr ⟨D,fd,rfl⟩),?_⟩
  apply (encode_agree _).mpr
  intro x hx
  exact ⟨And.right,fun a => ⟨hx,a⟩⟩

theorem canonical (ex : Exact4 F s Q zero H) (f : Family F L) (bot : F zero)
    (terms : ∀ x, S Q x → Terminal F x) :
    ∀ t ∈ [0,1,2,4,8], t ∈ H.map (tag Q) := by
  have nd := Q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have tp := terms Q.p (by simp [S,labels])
  have ti := terms Q.i (by simp [S,labels])
  have tj := terms Q.j (by simp [S,labels])
  have th := terms Q.h (by simp [S,labels])
  have byterm {a b : α} (tb : Terminal F b) (ne : a ≠ b) : bit (sing F a) b = 0 :=
    bit0 _ _ (fun t => ne (tb _ t).symm)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact tag_zero Q ▸ tag_rows ex bot
  · have e := tag_rows ex (f.singles Q.p)
    rw [tag_nat,bit1 _ _ (single_self F Q.p),byterm ti (by grind),
      byterm tj (by grind),byterm th (by grind)] at e
    exact e
  · have e := tag_rows ex (f.singles Q.i)
    rw [tag_nat,bit1 _ _ (single_self F Q.i),byterm tp (by grind),
      byterm tj (by grind),byterm th (by grind)] at e
    exact e
  · have e := tag_rows ex (f.singles Q.j)
    rw [tag_nat,bit1 _ _ (single_self F Q.j),byterm tp (by grind),
      byterm ti (by grind),byterm th (by grind)] at e
    exact e
  · have e := tag_rows ex (f.singles Q.h)
    rw [tag_nat,bit1 _ _ (single_self F Q.h),byterm tp (by grind),
      byterm ti (by grind),byterm tj (by grind)] at e
    exact e

theorem zero_loss (ex : Exact4 F s Q zero H) (f : Family F L) (bot : F zero)
    (terms : ∀ x, S Q x → Terminal F x)
    (imp : ∀ D, F D → D Q.p → D Q.i → D Q.h → D Q.j) : sum4 Q H ≤ -2 := by
  have cover : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [7,13,14,15] := by
    intro W m e
    have ne : tag Q W ≠ 11 := by
      intro eq
      obtain ⟨wp,wi,nj,wh⟩ := tag11 Q W eq
      obtain ⟨D,fd,rfl⟩ := empty_index.mp ((ex.2.2 _).mp m)
      exact nj ⟨by simp [S,labels],imp _ fd wp.2 wi.2 wh.2⟩
    have h := positive_tag _ e
    simp at h ⊢
    grind
  exact budget ex [7,13,14,15] [0,1,2,4,8] cover (by decide) (canonical ex f bot terms)

theorem empty_singleton (ex : Exact4 F s Q (labels [x]) H) (f : Family F L)
    (bot : F zero) (stars : Stars F) (first : First F s (S Q))
    (terms : ∀ z, S Q z → Terminal F z) : zero ∈ H := by
  obtain ⟨W,m⟩ := List.exists_mem_of_ne_nil H ex.2.1
  obtain ⟨st⟩ := (ex.2.2 W).mp m
  have outside := (first.1 x).mp (st.inside x (by simp [labels]))
  exact (ex.2.2 _).mpr (terminal_single first bot (f.singles x) terms outside stars)

theorem climb (d : Depth F D r) (fe : F E) (inc : Incl D E) : Depth F E r := by
  by_cases eq : D = E
  · exact eq ▸ d
  · exact shorten (Depth.next d fe ⟨inc,eq⟩) (Nat.le_succ _)

theorem pair_limit (hc : ClosedWhenGood F) (pc : PairCap F 4)
    (live : Active F s (S Q) W (labels [x,y])) (xy : x ≠ y)
    (sub : Incl W (pair F x y)) (d : Depth F (cl F W) r) : r + 2 ≤ 4 := by
  obtain ⟨st⟩ := live
  obtain ⟨T,ft,_,on⟩ := st.branches.allOn
  have fd := pair_closed hc ft (on x (by simp)) (on y (by simp))
  have nd : [x,y].Nodup := by simp [xy]
  obtain ⟨dg,le⟩ := depth_grow hc d fd ((cl_le_iff _ fd).mpr sub)
    (extensive F (labels [x,y])) st.branches.off.lift nd
  exact pc x y xy fd _ (climb dg fd le)

theorem minimum_pair (f : Family F L) (hc : ClosedWhenGood F) (pc : PairCap F 4)
    (ex : Exact4 F s Q (labels [x,y]) H) (xy : x ≠ y) :
    ∃ V ∈ H, V = proj (S Q) (pair F x y) ∧ (∀ W ∈ H, Incl V W) ∧
      F (cl F V) ∧ ∀ r, Depth F (cl F V) r → r + 2 ≤ 4 := by
  obtain ⟨W,m⟩ := List.exists_mem_of_ne_nil H ex.2.1
  obtain ⟨act,_,least⟩ := least_trace hc f.meets ((ex.2.2 W).mp m)
    (show Incl zero W from fun _ h => False.elim h)
  have eq : anchor F zero (labels [x,y]) = pair F x y := by
    unfold anchor pair
    have h : (fun a => zero a ∨ labels [x,y] a) = labels [x,y] := by
      funext a; simp [zero]
    rw [h]
  rw [eq] at act least
  have fd := act
  obtain ⟨st⟩ := fd
  exact ⟨_,(ex.2.2 _).mpr act,rfl,fun W w => least W ((ex.2.2 W).mp w)
    (fun _ h => False.elim h),(st.branches.base hc).1,
    fun _ d => pair_limit hc pc act xy (fun _ h => h.2) d⟩

theorem charge_one (ex : Exact4 F s Q U H)
    (one : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W = 14) :
    sum4 Q H ≤ 2 := by
  have pos : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [14] :=
    fun W w e => List.mem_singleton.mpr (one W w e)
  exact budget ex [14] [] pos List.nodup_nil (by simp)

theorem charge_low (ex : Exact4 F s Q U H)
    (one : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W = 14)
    (v : V ∈ H) : sum4 Q H ≤ 2 - (burn (tag Q V):Int) := by
  have pos : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [14] :=
    fun W w e => List.mem_singleton.mpr (one W w e)
  have req : ∀ t ∈ [tag Q V], t ∈ H.map (tag Q) := by
    intro t h
    have e := List.mem_singleton.mp h
    exact List.mem_map.mpr ⟨_,v,e.symm⟩
  have z := budget ex [14] [tag Q V] pos (by simp) req
  exact z

theorem no_positive (ex : Exact4 F s Q U H)
    (no : ∀ W ∈ H, 0 < earn (tag Q W) → False) : sum4 Q H ≤ 0 :=
  budget ex [] [] (fun W h e => (no W h e).elim) List.nodup_nil (by simp)

theorem ordered_table (Q : Quad α) (f : Family F L) (bot : F zero)
    (all : ∀ x, x ∈ G) :
    ∃ (s : Schedule α) (P : List (Token α)) (K : List (Region α)),
      First F s (S Q) ∧ K.Nodup ∧ zero ∈ K ∧
      (∀ U, U ∈ K ↔ ∃ W, Active F s (S Q) W U) ∧
      (∀ U ∈ K, Exact4 F s Q U (layer P U)) ∧ 0 ≤ layered (price (coins4 Q)) P K := by
  obtain ⟨s,first⟩ := schedule_exists F (S Q) all
  obtain ⟨P,K,_,nk,keys,groups,identity⟩ := exact_layers f.meets first.cover f.nd f.exactRows
  have z : zero ∈ K := (keys _).mpr
    ⟨proj (S Q) zero,empty_index.mpr ⟨_,bot,rfl⟩⟩
  refine ⟨s,P,K,first,nk,z,keys,?_,?_⟩
  · intro U m
    obtain ⟨W,hw⟩ := (keys U).mp m
    have h := ((groups U).2 W).mpr hw
    exact ⟨(groups U).1,fun e => List.not_mem_nil (e ▸ h),(groups U).2⟩
  · have supp : ∀ z ∈ coins4 Q, S Q z.1 := by
      intro z hz
      simp only [coins4,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> simp [S,labels]
    rw [←identity,columns L _ supp]
    exact revenue_nonneg f.weak _

theorem some_positive {P : List (Token α)} (m : zero ∈ K)
    (lo : 0 ≤ layered (price (coins4 Q)) P K) (neg : sum4 Q (layer P zero) < 0) :
    ∃ U ∈ K, U ≠ zero ∧ 0 < sum4 Q (layer P U) := by
  apply Classical.byContradiction
  intro none
  have upper : ∀ U ∈ K, sum4 Q (layer P U) ≤ 0 := by
    intro U h
    by_cases eq : U = zero
    · rw [eq]; omega
    · exact Int.not_lt.mp (fun p => none ⟨_,h,eq,p⟩)
  suffices ∀ R : List (Region α), (∀ U ∈ R, sum4 Q (layer P U) ≤ 0) →
      layered (price (coins4 Q)) P R ≤ (if zero ∈ R then -1 else 0) by
    have result := this K upper
    rw [ite_eq_left m] at result
    omega
  intro R
  induction R with
  | nil => intro _; simp [layered]
  | cons V R ih =>
    intro high
    have h := high V (by simp)
    have rem := ih (fun U w => high _ (List.mem_cons_of_mem _ w))
    rw [show layered (price (coins4 Q)) P (V::R) =
      sum4 Q (layer P V) + layered (price (coins4 Q)) P R by simp [sum4,layered]]
    by_cases eq : V = zero
    · subst V; simp only [List.mem_cons,true_or,ite_true]; split at rem <;> omega
    · simp only [List.mem_cons,Ne.symm eq,false_or]
      split at rem <;> split <;> first | contradiction | omega

structure Escape (F : Region α → Prop) (Q : Quad α) : Prop where
  h1 : ∀ D, F D → D Q.p → D Q.i → D Q.j → Depth F D 6
  h2 : ∀ D, F D → D Q.p → D Q.j → D Q.h → Depth F D 5
  h3 : ∀ D, F D → D Q.p → D Q.i → D Q.h → D Q.j
  ij : Depth F (pair F Q.i Q.j) 3
  ih : Depth F (pair F Q.i Q.h) 4
  jh : Depth F (pair F Q.j Q.h) 3

theorem escape_cases (data : Escape F Q) (hc : ClosedWhenGood F) (cap : Cap F 6)
    (act : Active F s (S Q) W (labels J)) (nd : J.Nodup) (nz : 0 < J.length)
    (e : 0 < earn (tag Q W)) :
    (J.length = 1 ∧ tag Q W = 13) ∨
      (J.length ≤ 2 ∧ ¬ W Q.p ∧ W Q.i ∧ W Q.j ∧ W Q.h ∧ tag Q W = 14) := by
  obtain ⟨st⟩ := act
  obtain ⟨fd,projW⟩ := st.branches.base hc
  have inc := extensive F W
  have imp (wp : W Q.p) (wi : W Q.i) (wh : W Q.h) : W Q.j :=
    projW ▸ (show proj (S Q) (cl F W) Q.j from
      ⟨by simp [S,labels],data.h3 _ fd (inc _ wp) (inc _ wi) (inc _ wh)⟩)
  have no (wp : W Q.p) (wi : W Q.i) (wj : W Q.j) : False := by
    have main := st.branches.rank hc cap nd
      (data.h1 _ fd (inc _ wp) (inc _ wi) (inc _ wj))
    omega
  rcases four_cases Q W e with ⟨a,b,c⟩|⟨a,_,c,d,t⟩|⟨a,b,d⟩|⟨a,b,c,d,t⟩
  · exact (no a b c).elim
  · have main := st.branches.rank hc cap nd
      (data.h2 _ fd (inc _ a) (inc _ c) (inc _ d))
    exact Or.inl ⟨by omega,t⟩
  · exact (no a b (imp a b d)).elim
  · have main := st.branches.rank hc cap nd
      (climb data.ih fd (pair_le fd (inc _ b) (inc _ d)))
    exact Or.inr ⟨by omega,a,b,c,d,t⟩

theorem escape_single (data : Escape F Q) (f : Family F L) (bot : F zero) (stars : Stars F)
    (first : First F s (S Q)) (terms : ∀ z, S Q z → Terminal F z)
    (hc : ClosedWhenGood F) (cap : Cap F 6)
    (ex : Exact4 F s Q (labels [x]) H) : sum4 Q H ≤ 0 := by
  have cover : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [13,14] := by
    intro W m e
    rcases escape_cases data hc cap ((ex.2.2 _).mp m) (by simp) (by simp) e with ⟨_,t⟩|⟨_,_,_,_,_,t⟩ <;>
      simp [t]
  have z := empty_singleton ex f bot stars first terms
  have req : ∀ t ∈ [0], t ∈ H.map (tag Q) := by
    intro t h
    rw [List.mem_singleton.mp h]
    exact List.mem_map.mpr ⟨_,z,tag_zero Q⟩
  exact budget ex [13,14] [0] cover (by simp) req

theorem escape_double (data : Escape F Q) (f : Family F L) (hc : ClosedWhenGood F)
    (cap : Cap F 6) (pc : PairCap F 4) (xy : x ≠ y)
    (ex : Exact4 F s Q (labels [x,y]) H) : sum4 Q H ≤ 0 := by
  have cond (W : Region α) (m : W ∈ H) (e : 0 < earn (tag Q W)) :
      ¬ W Q.p ∧ W Q.i ∧ W Q.j ∧ W Q.h ∧ tag Q W = 14 := by
    rcases escape_cases data hc cap ((ex.2.2 _).mp m) (by simp [xy]) (by simp) e with ⟨n,_⟩|⟨_,h⟩
    · simp at n
    · exact h
  by_cases some : ∃ W ∈ H, 0 < earn (tag Q W)
  · obtain ⟨W,m,e⟩ := some
    obtain ⟨V,v,_,least,fd,small⟩ := minimum_pair f hc pc ex xy
    have noP : ¬ V Q.p := fun a => (cond W m e).1 (least W m _ a)
    have few {a b : α} (d : Depth F (pair F a b) 3) (va : V a) (vb : V b) : False := by
      have high := small _ (climb d fd (pair_le fd (extensive F V a va) (extensive F V b vb)))
      omega
    have low := low_tag Q V noP (few data.ij) (few (shorten data.ih (by decide))) (few data.jh)
    have z := charge_low ex (fun t h p => (cond t h p).2.2.2.2) v
    omega
  · exact no_positive ex (fun W h e => some ⟨W,h,e⟩)

theorem forbid (Q : Quad α) (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (terms : ∀ x, S Q x → Terminal F x)
    (h1 : ∀ D, F D → D Q.p → D Q.i → D Q.j → Depth F D 6)
    (h2 : ∀ D, F D → D Q.p → D Q.j → D Q.h → Depth F D 5)
    (h3 : ∀ D, F D → D Q.p → D Q.i → D Q.h → D Q.j)
    (ij : Depth F (pair F Q.i Q.j) 3) (ih : Depth F (pair F Q.i Q.h) 4)
    (jh : Depth F (pair F Q.j Q.h) 3) : False := by
  let data : Escape F Q := ⟨h1,h2,h3,ij,ih,jh⟩
  have hc := closed_of_finite_meets F f.meets L (fun D => (f.exactRows D).mpr)
  have pc := pair_cap f bot cap
  obtain ⟨s,P,K,t,_,z,_,groups,low⟩ := ordered_table Q f bot all
  have neg := zero_loss (groups _ z) f bot terms h3
  obtain ⟨U,m,nz,pos⟩ := some_positive z low (by omega)
  have ex := groups U m
  obtain ⟨J,nd,rfl⟩ := H7MaskAssembly.enumerate ng all U
  match J with
  | [] => exact nz (by funext x; simp [labels,zero])
  | [x] => exact Int.not_lt.mpr (escape_single data f bot stars t terms hc cap ex) pos
  | [x,y] =>
    have xy : x ≠ y := by simpa using nd
    exact Int.not_lt.mpr (escape_double data f hc cap pc xy ex) pos
  | x::y::w::xs =>
    have no : ∀ W ∈ layer P (labels (x::y::w::xs)), 0 < earn (tag Q W) → False := by
      intro W wh e
      rcases escape_cases data hc cap ((ex.2.2 _).mp wh) nd (by simp) e with ⟨n,_⟩|⟨n,_⟩ <;>
        simp at n
    exact Int.not_lt.mpr (no_positive ex no) pos

set_option pp.fullNames true
#print axioms budget
#print axioms zero_loss
#print axioms pair_limit
#print axioms escape_single
#print axioms escape_double
#print axioms forbid
end
end H7FourBase
