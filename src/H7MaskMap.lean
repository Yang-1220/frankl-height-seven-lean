import H7OrderedMargins
import H7TraceLocal

/-! Ordered active traces as seven-bit masks. The order is P,a,x,y,u,v,w.
The bit operations and all weighted scores are transported explicitly. -/
namespace H7MaskMap
open FranklGenerators H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {S U V W D : Region α} {G : List α} {K H : List (Region α)}

structure Alphabet (α : Type u) where
  p : α
  a : α
  x : α
  y : α
  u : α
  v : α
  w : α
  nd : [p,a,x,y,u,v,w].Nodup

variable (B : Alphabet α)
def alphabet : List α := [B.p,B.a,B.x,B.y,B.u,B.v,B.w]
def retained := labels (alphabet B)
def coins := seven B.p B.a B.x B.y B.u B.v B.w
def bit (W : Region α) (x : α) := (decide (W x)).toNat
def encode : List α → Region α → Nat
  | [],_ => 0
  | x::G,W => bit W x + 2 * encode G W
def mask (W : Region α) := encode (alphabet B) W
def masks (H : List (Region α)) := H.map (mask B)

theorem bitSmall (W : Region α) (x : α) : bit W x < 2 := by
  unfold bit
  cases decide (W x) <;> decide

theorem bitTrue (W : Region α) (x : α) : bit W x = 1 ↔ W x := by
  simp [bit]

theorem encode_lt (G : List α) (W : Region α) : encode G W < 2^G.length := by
  induction G with
  | nil => simp [encode]
  | cons x G ih =>
    rw [List.length_cons,Nat.pow_succ,encode]
    have := bitSmall W x
    omega

theorem mask_lt (W : Region α) : mask B W < 128 := encode_lt (alphabet B) W

theorem test_head (G : List α) (W : Region α) (x : α) :
    (encode (x::G) W).testBit 0 = decide (W x) := by
  have bound := bitSmall W x
  rw [Nat.testBit_zero,encode,show (bit W x + 2 * encode G W) % 2 = bit W x by omega]
  simp [bitTrue]

theorem test_tail (G : List α) (W : Region α) (x : α) (i : Nat) :
    (encode (x::G) W).testBit (i+1) = (encode G W).testBit i := by
  have := bitSmall W x
  rw [Nat.testBit_add_one,encode,show (bit W x + 2 * encode G W)/2 = encode G W by omega]

theorem encode_meet (G : List α) (U V : Region α) :
    encode G (proj U V) = encode G U &&& encode G V := by
  induction G with
  | nil => simp [encode]
  | cons x G ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and,test_head,test_head,test_head]
      by_cases h : U x <;> simp [proj,h]
    | succ i => rw [Nat.testBit_and,test_tail,test_tail,test_tail,ih,Nat.testBit_and]

theorem encode_agree (G : List α) :
    encode G U = encode G V ↔ ∀ x ∈ G, U x ↔ V x := by
  induction G with
  | nil => simp [encode]
  | cons x G ih =>
    constructor
    · intro eq y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · have test := congrArg (fun n => Nat.testBit n 0) eq
        simp only [test_head] at test
        exact of_decide_eq_true (by simp [decide_eq_decide] at test; simp [test])
      · have bu := bitSmall U x
        have bv := bitSmall V x
        rw [encode,encode] at eq
        exact ih.mp (by omega) y mem
    · intro h
      have hx := h x (List.mem_cons_self ..)
      have bx : bit U x = bit V x := by simp [bit,hx]
      rw [encode,encode,bx,ih.mpr (fun y m => h y (List.mem_cons_of_mem _ m))]

theorem mask_meet (U V : Region α) :
    mask B (proj U V) = mask B U &&& mask B V := encode_meet _ _ _

theorem mask_eq (u : Incl U (retained B)) (v : Incl V (retained B)) :
    mask B U = mask B V ↔ U = V := by
  refine ⟨?_,fun e => e ▸ rfl⟩
  intro e
  have agree := (encode_agree (alphabet B)).mp e
  exact incl_antisymm (fun x h => (agree _ (u _ h)).mp h)
    (fun x h => (agree _ (v _ h)).mpr h)

theorem sub_iff (u : Incl U (retained B)) :
    H7Trace.sub (mask B U) (mask B V) = true ↔ Incl U V := by
  rw [H7Trace.sub,beq_iff_eq,← mask_meet]
  have z : Incl (proj U V) (retained B) := fun x h => u x h.1
  rw [mask_eq B z u]
  constructor
  · intro eq x hx
    have h : proj U V x := eq.symm ▸ hx
    exact h.2
  · intro uv
    exact incl_antisymm (fun _ h => h.1) (fun x h => ⟨h,uv _ h⟩)

theorem pow_sub (n t : Nat) : H7Trace.sub (2^n) t = true ↔ t.testBit n = true := by
  rw [H7Trace.sub,beq_iff_eq]
  constructor
  · intro e
    have bitEq := congrArg (fun m => Nat.testBit m n) e
    simpa [Nat.testBit_two_pow] using bitEq
  · intro yes
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : n = i
    · subst i
      simp [yes]
    · simp [e]

theorem digit (t n : Nat) : ((t >>> n) &&& 1) = (t.testBit n).toNat := by
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ n) with h | h <;> simp [h]

theorem low_digit (t : Nat) : (t &&& 1) = (t.testBit 0).toNat := by
  simpa using digit t 0

theorem weight_digits (t : Nat) : H7Trace.weight t =
    10*(t.testBit 0).toNat + 8*(t.testBit 1).toNat +
    10*(t.testBit 2).toNat + 10*(t.testBit 3).toNat +
    8*(t.testBit 4).toNat + 8*(t.testBit 5).toNat + 8*(t.testBit 6).toNat := by
  simp only [H7Trace.weight,H7Trace.width,digit]
  simp only [low_digit,Nat.testBit_and]
  simp only [show (13:Nat).testBit 0 = true by decide,
    show (13:Nat).testBit 1 = false by decide,
    show (13:Nat).testBit 2 = true by decide,
    show (13:Nat).testBit 3 = true by decide,
    show (13:Nat).testBit 4 = false by decide,
    show (13:Nat).testBit 5 = false by decide,
    show (13:Nat).testBit 6 = false by decide,Bool.and_true,Bool.and_false,
    Bool.toNat_false]
  omega

theorem digit0 (W : Region α) : (mask B W).testBit 0 = decide (W B.p) := by
  unfold mask alphabet
  simp only [test_head]

theorem digit1 (W : Region α) : (mask B W).testBit 1 = decide (W B.a) := by
  unfold mask alphabet
  change (encode _ W).testBit (0+1) = _
  simp only [test_head,test_tail]

theorem digit2 (W : Region α) : (mask B W).testBit 2 = decide (W B.x) := by
  unfold mask alphabet
  change (encode _ W).testBit (1+1) = _
  simp only [test_head,test_tail]

theorem digit3 (W : Region α) : (mask B W).testBit 3 = decide (W B.y) := by
  unfold mask alphabet
  change (encode _ W).testBit (2+1) = _
  simp only [test_head,test_tail]

theorem digit4 (W : Region α) : (mask B W).testBit 4 = decide (W B.u) := by
  unfold mask alphabet
  change (encode _ W).testBit (3+1) = _
  simp only [test_head,test_tail]

theorem digit5 (W : Region α) : (mask B W).testBit 5 = decide (W B.v) := by
  unfold mask alphabet
  change (encode _ W).testBit (4+1) = _
  simp only [test_head,test_tail]

theorem digit6 (W : Region α) : (mask B W).testBit 6 = decide (W B.w) := by
  unfold mask alphabet
  change (encode _ W).testBit (5+1) = _
  simp only [test_head,test_tail]

theorem conditional (W : Region α) (x : α) (k : Nat) :
    ((k*(decide (W x)).toNat:Nat):Int) = if W x then (k:Int) else 0 := by
  by_cases e : W x <;> simp [e]

theorem score (W : Region α) :
    price (coins B) W =
      (H7Trace.gain (mask B W) : Int) - (H7Trace.loss (mask B W) : Int) := by
  have core (t : Nat) : (H7Trace.gain t:Int) - H7Trace.loss t = (H7Trace.weight t:Int)-31 := by
    unfold H7Trace.gain H7Trace.loss
    omega
  rw [core,weight_digits,coins,price_seven]
  simp only [digit0,digit1,digit2,digit3,digit4,digit5,digit6,
    Int.natCast_add,conditional]
  rfl

theorem lifted_score (H : List (Region α)) :
    total (price (coins B)) H =
      (H7Trace.total H7Trace.gain (masks B H):Int) - H7Trace.total H7Trace.loss (masks B H) := by
  induction H with
  | nil => simp [total,masks,H7Trace.total]
  | cons W H ih =>
    unfold total masks at *
    rw [List.map_cons,List.sum_cons,score,ih,List.map_cons,H7Trace.total,H7Trace.total]
    omega

theorem supported (h : Active F s (retained B) W U) : Incl W (retained B) := by
  obtain ⟨g⟩ := h
  intro x hx
  have t : proj (retained B) (g.run ones) x := (g.trace ones).symm ▸ hx
  exact t.1

theorem inject_masks (nd : H.Nodup) (supported : ∀ W ∈ H, Incl W (retained B)) :
    (masks B H).Nodup := by
  induction H with
  | nil => simp [masks]
  | cons W H ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have other := fun V h => supported V (List.mem_cons_of_mem W h)
    change (mask B W :: masks B H).Nodup
    refine List.nodup_cons.mpr ⟨?_,ih tail other⟩
    intro mem
    obtain ⟨V,hV,eq⟩ := List.mem_map.mp mem
    have e := (mask_eq B (other _ hV) (supported W (by simp))).mp eq
    exact out (e ▸ hV)

theorem meet_masks (meets : InterClosed F)
    (exactH : ∀ W, W ∈ H ↔ Active F s (retained B) W U) :
    H7Trace.Meet (masks B H) := by
  intro i mi j mj
  obtain ⟨W,mw,rfl⟩ := List.mem_map.mp mi
  obtain ⟨V,mv,rfl⟩ := List.mem_map.mp mj
  have z := active_meet meets ((exactH _).mp mw) ((exactH _).mp mv)
  exact List.mem_map.mpr ⟨proj W V,(exactH _).mpr z,mask_meet B W V⟩

theorem absorb (x y : Nat) : x &&& (x ||| y) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_or]
  cases x.testBit i <;> simp

theorem sub_or (x y t : Nat) :
    H7Trace.sub (x ||| y) t = true ↔
    H7Trace.sub x t = true ∧ H7Trace.sub y t = true := by
  simp only [H7Trace.sub,beq_iff_eq]
  constructor
  · intro h
    have left : x &&& t = x := by
      calc
        _ = (x &&& (x ||| y)) &&& t := by rw [absorb]
        _ = x := by rw [Nat.and_assoc,h,absorb]
    have right : y &&& t = y := by
      rw [Nat.or_comm] at h
      calc
        _ = (y &&& (y ||| x)) &&& t := by rw [absorb]
        _ = y := by rw [Nat.and_assoc,h,absorb]
    exact ⟨left,right⟩
  · rintro ⟨a,b⟩
    rw [Nat.and_or_distrib_right,a,b]

theorem sub1 (W : Region α) :
    H7Trace.sub 1 (mask B W) = true ↔ W B.p := by
  change H7Trace.sub (2^0) _ = true ↔ _
  rw [pow_sub,digit0,decide_eq_true_eq]

theorem sub2 (W : Region α) :
    H7Trace.sub 2 (mask B W) = true ↔ W B.a := by
  change H7Trace.sub (2^1) _ = true ↔ _
  rw [pow_sub,digit1,decide_eq_true_eq]

theorem sub4 (W : Region α) :
    H7Trace.sub 4 (mask B W) = true ↔ W B.x := by
  change H7Trace.sub (2^2) _ = true ↔ _
  rw [pow_sub,digit2,decide_eq_true_eq]

theorem sub8 (W : Region α) :
    H7Trace.sub 8 (mask B W) = true ↔ W B.y := by
  change H7Trace.sub (2^3) _ = true ↔ _
  rw [pow_sub,digit3,decide_eq_true_eq]

theorem sub16 (W : Region α) :
    H7Trace.sub 16 (mask B W) = true ↔ W B.u := by
  change H7Trace.sub (2^4) _ = true ↔ _
  rw [pow_sub,digit4,decide_eq_true_eq]

theorem sub32 (W : Region α) :
    H7Trace.sub 32 (mask B W) = true ↔ W B.v := by
  change H7Trace.sub (2^5) _ = true ↔ _
  rw [pow_sub,digit5,decide_eq_true_eq]

theorem sub64 (W : Region α) :
    H7Trace.sub 64 (mask B W) = true ↔ W B.w := by
  change H7Trace.sub (2^6) _ = true ↔ _
  rw [pow_sub,digit6,decide_eq_true_eq]

theorem sub3 (W : Region α) :
    H7Trace.sub 3 (mask B W) = true ↔ W B.p ∧ W B.a := by
  change H7Trace.sub (1 ||| 2) _ = true ↔ _
  rw [sub_or,sub1,sub2]

theorem sub6 (W : Region α) :
    H7Trace.sub 6 (mask B W) = true ↔ W B.a ∧ W B.x := by
  change H7Trace.sub (2 ||| 4) _ = true ↔ _
  rw [sub_or,sub2,sub4]

theorem sub12 (W : Region α) :
    H7Trace.sub 12 (mask B W) = true ↔ W B.x ∧ W B.y := by
  change H7Trace.sub (4 ||| 8) _ = true ↔ _
  rw [sub_or,sub4,sub8]

theorem sub112 (W : Region α) :
    H7Trace.sub 112 (mask B W) = true ↔ W B.u ∧ W B.v ∧ W B.w := by
  change H7Trace.sub (16 ||| (32 ||| 64)) _ = true ↔ _
  rw [sub_or,sub_or,sub16,sub32,sub64]

theorem width_mask (W : Region α) :
    H7Trace.width (mask B W) =
       bit W B.p + bit W B.a + bit W B.x + bit W B.y + bit W B.u + bit W B.v + bit W B.w := by
  simp only [H7Trace.width,digit]
  simp only [low_digit,digit0,digit1,digit2,digit3,digit4,digit5,digit6,bit]

theorem positive_width {t : Nat} (lt : t < 128) (sz : H7Trace.width t ≤ 3) :
    H7Trace.gain t = 0 := by
  have cert : ((List.range 128).all fun z =>
      !(decide (H7Trace.width z ≤ 3)) || H7Trace.gain z == 0) = true := by decide +kernel
  have ok := List.all_eq_true.mp cert t (List.mem_range.mpr lt)
  simpa [sz] using ok

#print axioms mask_lt
#print axioms mask_eq
#print axioms sub_iff
#print axioms lifted_score
#print axioms meet_masks
#print axioms width_mask
#print axioms positive_width
end
end H7MaskMap

