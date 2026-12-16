import H7LeafForced

/-! Small alphabets. Standard encode/meet identities adapted from
R18 H7MaskMap; no dependence on the rank-four or seven-bit checker. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def bit (W : Region α) (x : α) := (decide (W x)).toNat
def encode : List α → Region α → Nat
  | [],_ => 0
  | x::G,W => bit W x + 2 * encode G W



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



def box (J : List α) (H : List (Region α)) := H.map (encode J)

theorem map_any {β : Type} {f : α → β} (nd : J.Nodup)
    (inj : ∀ x ∈ J, ∀ y ∈ J, f x = f y → x = y) : (J.map f).Nodup := by
  induction J with
  | nil => simp
  | cons x J ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih tail (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro hh
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hh
    exact out ((inj y (by simp [hy]) x (by simp) eq) ▸ hy)

theorem inject_box (ex : Exact F s (labels I) U H) : (box I H).Nodup := by
  have supp : ∀ W∈H, Incl W (labels I) :=
    fun _ m => subset_retained ((ex.2.2 _).mp m)
  have eq : ∀ W ∈ H, ∀ V ∈ H, encode I W = encode I V → W=V := by
    intro W mw V mv e
    have same := (encode_agree I).mp e
    exact incl_antisymm (fun x h => (same _ (supp W mw x h)).mp h)
      (fun x h => (same _ (supp V mv x h)).mpr h)
  exact map_any (f:=encode I) ex.1 eq

theorem zeroCode (J : List α) : encode J zero = 0 := by
  induction J with
  | nil => rfl
  | cons x J ih =>
    have n : bit zero x ≠ 1 := fun h => (bitTrue zero x).mp h
    have b := bitSmall zero x
    rw [encode,ih]
    omega

def Meet (B : List Nat) := ∀ x∈B, ∀ y∈B, x &&& y ∈ B
theorem meet_box (c : System F L G) (ex : Exact F s (labels I) U H) : Meet (box I H) := by
  intro m hm n hn
  obtain ⟨W,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hn
  have mem := (ex.2.2 _).mpr (active_meet c.family.meets ((ex.2.2 _).mp hw)
    ((ex.2.2 _).mp hv))
  exact List.mem_map.mpr ⟨_,mem,encode_meet I W V⟩

def votes (J : List α) : Coins α := J.map (fun x => (x,1))
def mass : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,t => t%2 + mass n (t/2)

theorem price_mask (J : List α) (W : Region α) :
    price (votes J) W = 2 * (mass J.length (encode J W) : Int) - J.length := by
  induction J with
  | nil => simp [votes,price,mass]
  | cons x J ih =>
    rw [show votes (x::J) = (x,1)::votes J from rfl,price,ih,List.length_cons,encode,mass]
    have b := bitSmall W x
    rw [show (bit W x + 2*encode J W)%2 = bit W x by omega,
        show (bit W x + 2*encode J W)/2 = encode J W by omega]
    by_cases hx : W x <;> simp [bit,hx] <;> omega

def net (n t : Nat) : Int := 2 * (mass n t : Int) - n
def plus (n t : Nat) : Nat := (net n t).toNat
def minus (n t : Nat) : Nat := (-(net n t)).toNat
def acc (f : Nat → Nat) (X : List Nat) := (X.map f).sum

theorem acc_cons (f : Nat → Nat) (x : Nat) (X : List Nat) :
    acc f (x::X) = f x + acc f X := by simp [acc]

theorem acc_erase (f : Nat → Nat) {X : List Nat} {t : Nat} (h : t∈X) :
    acc f X = f t + acc f (X.erase t) := by
  induction X with
  | nil => simp at h
  | cons q X ih =>
    by_cases e : q=t
    · subst q; simp [acc]
    · have h' := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp only [List.erase_cons_tail (by simpa using e : ¬ (q == t) = true),acc_cons]
      have := ih h'
      omega

theorem acc_le (f : Nat → Nat) {X Y : List Nat} (nd : X.Nodup)
    (sub : ∀ t ∈ X, 0 < f t → t∈Y) : acc f X ≤ acc f Y := by
  induction X generalizing Y with
  | nil => simp [acc]
  | cons t X ih =>
    obtain ⟨o,n⟩ := List.nodup_cons.mp nd
    rw [acc_cons]
    by_cases pos : 0 < f t
    · have ty := sub _ (by simp) pos
      rw [acc_erase f ty]
      apply Nat.add_le_add_left
      apply ih n
      intro v vx vp
      have e : v ≠ t := fun eq => o (eq ▸ vx)
      exact (List.mem_erase_of_ne e).mpr (sub _ (by simp [vx]) vp)
    · have := ih (Y:=Y) n (fun u m => sub u (by simp [m]))
      omega

def flag (B : List Nat) (t : Nat) : Nat := if t ∈ B then 1 else 0
@[simp] theorem flag_iff (B : List Nat) (t : Nat) : flag B t = 1 ↔ t ∈ B := by
  simp [flag]

theorem flag_small (B : List Nat) (t : Nat) : flag B t ≤ 1 := by
  unfold flag; split <;> omega

def avail (f : Nat → Nat) (B : List Nat) (t : Nat) := f t * flag B t

theorem acc_live (f : Nat → Nat) (B : List Nat) : acc f B = acc (avail f B) B := by
  unfold acc
  rw [show B.map (avail f B) = B.map f from
    List.map_inj_left.mpr (fun _ m => by simp [avail,flag,m])]

theorem local_score {n : Nat} {f : Region α → Int}
    (ex : Exact F s (labels I) U H) (score : ∀ W, f W = net n (encode I W))
    (pay costs : List Nat) (nc : costs.Nodup)
    (positive : ∀ W∈H, 0 < f W → encode I W ∈ pay) :
    total f H ≤ (acc (avail (plus n) (box I H)) pay : Int) -
      acc (avail (minus n) (box I H)) costs := by
  let B := box I H
  have upper : acc (plus n) B ≤ acc (avail (plus n) B) pay := by
    rw [acc_live]
    apply acc_le _ (inject_box ex)
    intro t ht hp
    obtain ⟨W,m,rfl⟩ := List.mem_map.mp ht
    apply positive W m
    rw [score]
    unfold avail plus at hp
    have := Nat.pos_of_mul_pos_right hp
    omega
  have lower : acc (avail (minus n) B) costs ≤ acc (minus n) B := by
    rw [acc_live (minus n) B]
    apply acc_le _ nc
    intro t _ hh
    exact (flag_iff B t).mp (by have := Nat.pos_of_mul_pos_left hh; have := flag_small B t; omega)
  have eq : total f H = (acc (plus n) B : Int) - acc (minus n) B := by
    dsimp [B,box,total,acc]
    clear upper lower ex B positive
    induction H with
    | nil => simp
    | cons W H ih =>
      simp only [List.map_cons,List.sum_cons,score]
      unfold plus minus at *
      omega
  dsimp only [B] at upper lower eq
  omega

theorem vote_score (J : List α) (W : Region α) :
    price (votes J) W = net J.length (encode J W) := price_mask J W

theorem all_votes (J : List α) : ∀ z∈votes J, labels J z.1 := by
  intro z hz
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hz
  exact m

#print axioms local_score
end
end H7Leaf

