import H7TriangleFiveMap
namespace H7Triangle
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Branches H7Ordered
open H7OrderedBasis H7OrderedMargins H7Leaf Classical
noncomputable section
universe ℓ
variable {α : Type ℓ} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B M N : Region α}
variable {p a b c d e i j h k t u v w x y z : α} {r n : Nat}
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


def five1 (K : List Nat) := flag K 1 + flag K 2 + flag K 4 + flag K 8 + flag K 16
def five2 (K : List Nat) := flag K 3 + flag K 5 + flag K 6 + flag K 9 + flag K 10 + flag K 12 + flag K 17 + flag K 18 + flag K 20 + flag K 24
def five3 (K : List Nat) := flag K 7 + flag K 11 + flag K 13 + flag K 14 + flag K 19 + flag K 21 + flag K 22 + flag K 25 + flag K 26 + flag K 28
def five4 (K : List Nat) := flag K 15 + flag K 23 + flag K 27 + flag K 29 + flag K 30

theorem upper5 (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    let K := box [a,b,c,i,j] H
    total (price (votes [a,b,c,i,j])) H ≤
      ((five3 K + 3 * five4 K + 5 * flag K 31 : Nat) : Int) -
      ((five2 K + 3 * five1 K + 5 * flag K 0 : Nat) : Int) := by
  intro K
  have v : ∀ W ∈ H, 0 < price (votes [a,b,c,i,j]) W →
      encode [a,b,c,i,j] W ∈ [7,11,13,14,19,21,22,25,26,28,15,23,27,29,30,31] := by
    intro W _ pos
    by_cases ha : W a <;> by_cases hb : W b <;> by_cases hc : W c <;>
      by_cases hi : W i <;> by_cases hj : W j <;>
      simp [price,votes,ha,hb,hc,hi,hj,encode,bit] at pos ⊢
  have up :
    total (price (votes [a,b,c,i,j])) H ≤
      ((1 * flag K 7 + (1 * flag K 11 + (1 * flag K 13 + (1 * flag K 14 + (1 * flag K 19 + (1 * flag K 21 + (1 * flag K 22 + (1 * flag K 25 + (1 * flag K 26 + (1 * flag K 28 + (3 * flag K 15 + (3 * flag K 23 + (3 * flag K 27 + (3 * flag K 29 + (3 * flag K 30 + (5 * flag K 31 + (0)))))))))))))))) : Nat) : Int) -
      ((5 * flag K 0 + (3 * flag K 1 + (3 * flag K 2 + (3 * flag K 4 + (3 * flag K 8 + (3 * flag K 16 + (1 * flag K 3 + (1 * flag K 5 + (1 * flag K 6 + (1 * flag K 9 + (1 * flag K 10 + (1 * flag K 12 + (1 * flag K 17 + (1 * flag K 18 + (1 * flag K 20 + (1 * flag K 24 + (0)))))))))))))))) : Nat) : Int) :=
    vote_local ex [7,11,13,14,19,21,22,25,26,28,15,23,27,29,30,31] [0,1,2,4,8,16,3,5,6,9,10,12,17,18,20,24] (by decide) v
  unfold five3 five4 five2 five1
  omega

theorem codeg {K : List Nat} (m : Meet K) (u v w p : Nat)
    (uv : u &&& v = p) (uw : u &&& w = p) (vw : v &&& w = p) :
    flag K u + flag K v + flag K w ≤ 1 + 2 * flag K p := by
  have a := charge m u v
  have b := charge m u w
  have c := charge m v w
  rw [uv] at a
  rw [uw] at b
  rw [vw] at c
  omega

/-- Count each retained pair in its three possible incident triples. -/
theorem five_inc {K : List Nat} (m : Meet K) : 3 * five3 K ≤ 10 + 2 * five2 K := by
  have h3 := codeg m 7 11 19 3 rfl rfl rfl
  have h5 := codeg m 7 13 21 5 rfl rfl rfl
  have h6 := codeg m 7 14 22 6 rfl rfl rfl
  have h9 := codeg m 11 13 25 9 rfl rfl rfl
  have h10 := codeg m 11 14 26 10 rfl rfl rfl
  have h12 := codeg m 13 14 28 12 rfl rfl rfl
  have h17 := codeg m 19 21 25 17 rfl rfl rfl
  have h18 := codeg m 19 22 26 18 rfl rfl rfl
  have h20 := codeg m 21 22 28 20 rfl rfl rfl
  have h24 := codeg m 25 26 28 24 rfl rfl rfl
  unfold five3 five2
  omega

/-- Each active anchor triple meets every other one in a singleton
or a pair. An anchor pair occurs in only two other triples. -/
theorem five_anchor {K : List Nat} (m : Meet K) :
    five3 K ≤ 1 + 2 * five2 K + 3 * five1 K := by
  have hit (x y : Nat) (hx : x ∈ K) : flag K y ≤ flag K (x &&& y) := by
    have a := charge m x y
    have b := (flag_iff _ _).mpr hx
    omega
  by_cases a7 : 7 ∈ K
  · have h := flag_small K 7
    have h11 : flag K 11 ≤ flag K 3 := hit 7 11 a7
    have h13 : flag K 13 ≤ flag K 5 := hit 7 13 a7
    have h14 : flag K 14 ≤ flag K 6 := hit 7 14 a7
    have h19 : flag K 19 ≤ flag K 3 := hit 7 19 a7
    have h21 : flag K 21 ≤ flag K 5 := hit 7 21 a7
    have h22 : flag K 22 ≤ flag K 6 := hit 7 22 a7
    have h25 : flag K 25 ≤ flag K 1 := hit 7 25 a7
    have h26 : flag K 26 ≤ flag K 2 := hit 7 26 a7
    have h28 : flag K 28 ≤ flag K 4 := hit 7 28 a7
    unfold five3 five2 five1
    omega
  by_cases a11 : 11 ∈ K
  · have h := flag_small K 11
    have h7 : flag K 7 ≤ flag K 3 := hit 11 7 a11
    have h13 : flag K 13 ≤ flag K 9 := hit 11 13 a11
    have h14 : flag K 14 ≤ flag K 10 := hit 11 14 a11
    have h19 : flag K 19 ≤ flag K 3 := hit 11 19 a11
    have h21 : flag K 21 ≤ flag K 1 := hit 11 21 a11
    have h22 : flag K 22 ≤ flag K 2 := hit 11 22 a11
    have h25 : flag K 25 ≤ flag K 9 := hit 11 25 a11
    have h26 : flag K 26 ≤ flag K 10 := hit 11 26 a11
    have h28 : flag K 28 ≤ flag K 8 := hit 11 28 a11
    unfold five3 five2 five1
    omega
  by_cases a13 : 13 ∈ K
  · have h := flag_small K 13
    have h7 : flag K 7 ≤ flag K 5 := hit 13 7 a13
    have h11 : flag K 11 ≤ flag K 9 := hit 13 11 a13
    have h14 : flag K 14 ≤ flag K 12 := hit 13 14 a13
    have h19 : flag K 19 ≤ flag K 1 := hit 13 19 a13
    have h21 : flag K 21 ≤ flag K 5 := hit 13 21 a13
    have h22 : flag K 22 ≤ flag K 4 := hit 13 22 a13
    have h25 : flag K 25 ≤ flag K 9 := hit 13 25 a13
    have h26 : flag K 26 ≤ flag K 8 := hit 13 26 a13
    have h28 : flag K 28 ≤ flag K 12 := hit 13 28 a13
    unfold five3 five2 five1
    omega
  by_cases a14 : 14 ∈ K
  · have h := flag_small K 14
    have h7 : flag K 7 ≤ flag K 6 := hit 14 7 a14
    have h11 : flag K 11 ≤ flag K 10 := hit 14 11 a14
    have h13 : flag K 13 ≤ flag K 12 := hit 14 13 a14
    have h19 : flag K 19 ≤ flag K 2 := hit 14 19 a14
    have h21 : flag K 21 ≤ flag K 4 := hit 14 21 a14
    have h22 : flag K 22 ≤ flag K 6 := hit 14 22 a14
    have h25 : flag K 25 ≤ flag K 8 := hit 14 25 a14
    have h26 : flag K 26 ≤ flag K 10 := hit 14 26 a14
    have h28 : flag K 28 ≤ flag K 12 := hit 14 28 a14
    unfold five3 five2 five1
    omega
  by_cases a19 : 19 ∈ K
  · have h := flag_small K 19
    have h7 : flag K 7 ≤ flag K 3 := hit 19 7 a19
    have h11 : flag K 11 ≤ flag K 3 := hit 19 11 a19
    have h13 : flag K 13 ≤ flag K 1 := hit 19 13 a19
    have h14 : flag K 14 ≤ flag K 2 := hit 19 14 a19
    have h21 : flag K 21 ≤ flag K 17 := hit 19 21 a19
    have h22 : flag K 22 ≤ flag K 18 := hit 19 22 a19
    have h25 : flag K 25 ≤ flag K 17 := hit 19 25 a19
    have h26 : flag K 26 ≤ flag K 18 := hit 19 26 a19
    have h28 : flag K 28 ≤ flag K 16 := hit 19 28 a19
    unfold five3 five2 five1
    omega
  by_cases a21 : 21 ∈ K
  · have h := flag_small K 21
    have h7 : flag K 7 ≤ flag K 5 := hit 21 7 a21
    have h11 : flag K 11 ≤ flag K 1 := hit 21 11 a21
    have h13 : flag K 13 ≤ flag K 5 := hit 21 13 a21
    have h14 : flag K 14 ≤ flag K 4 := hit 21 14 a21
    have h19 : flag K 19 ≤ flag K 17 := hit 21 19 a21
    have h22 : flag K 22 ≤ flag K 20 := hit 21 22 a21
    have h25 : flag K 25 ≤ flag K 17 := hit 21 25 a21
    have h26 : flag K 26 ≤ flag K 16 := hit 21 26 a21
    have h28 : flag K 28 ≤ flag K 20 := hit 21 28 a21
    unfold five3 five2 five1
    omega
  by_cases a22 : 22 ∈ K
  · have h := flag_small K 22
    have h7 : flag K 7 ≤ flag K 6 := hit 22 7 a22
    have h11 : flag K 11 ≤ flag K 2 := hit 22 11 a22
    have h13 : flag K 13 ≤ flag K 4 := hit 22 13 a22
    have h14 : flag K 14 ≤ flag K 6 := hit 22 14 a22
    have h19 : flag K 19 ≤ flag K 18 := hit 22 19 a22
    have h21 : flag K 21 ≤ flag K 20 := hit 22 21 a22
    have h25 : flag K 25 ≤ flag K 16 := hit 22 25 a22
    have h26 : flag K 26 ≤ flag K 18 := hit 22 26 a22
    have h28 : flag K 28 ≤ flag K 20 := hit 22 28 a22
    unfold five3 five2 five1
    omega
  by_cases a25 : 25 ∈ K
  · have h := flag_small K 25
    have h7 : flag K 7 ≤ flag K 1 := hit 25 7 a25
    have h11 : flag K 11 ≤ flag K 9 := hit 25 11 a25
    have h13 : flag K 13 ≤ flag K 9 := hit 25 13 a25
    have h14 : flag K 14 ≤ flag K 8 := hit 25 14 a25
    have h19 : flag K 19 ≤ flag K 17 := hit 25 19 a25
    have h21 : flag K 21 ≤ flag K 17 := hit 25 21 a25
    have h22 : flag K 22 ≤ flag K 16 := hit 25 22 a25
    have h26 : flag K 26 ≤ flag K 24 := hit 25 26 a25
    have h28 : flag K 28 ≤ flag K 24 := hit 25 28 a25
    unfold five3 five2 five1
    omega
  by_cases a26 : 26 ∈ K
  · have h := flag_small K 26
    have h7 : flag K 7 ≤ flag K 2 := hit 26 7 a26
    have h11 : flag K 11 ≤ flag K 10 := hit 26 11 a26
    have h13 : flag K 13 ≤ flag K 8 := hit 26 13 a26
    have h14 : flag K 14 ≤ flag K 10 := hit 26 14 a26
    have h19 : flag K 19 ≤ flag K 18 := hit 26 19 a26
    have h21 : flag K 21 ≤ flag K 16 := hit 26 21 a26
    have h22 : flag K 22 ≤ flag K 18 := hit 26 22 a26
    have h25 : flag K 25 ≤ flag K 24 := hit 26 25 a26
    have h28 : flag K 28 ≤ flag K 24 := hit 26 28 a26
    unfold five3 five2 five1
    omega
  by_cases a28 : 28 ∈ K
  · have h := flag_small K 28
    have h7 : flag K 7 ≤ flag K 4 := hit 28 7 a28
    have h11 : flag K 11 ≤ flag K 8 := hit 28 11 a28
    have h13 : flag K 13 ≤ flag K 12 := hit 28 13 a28
    have h14 : flag K 14 ≤ flag K 12 := hit 28 14 a28
    have h19 : flag K 19 ≤ flag K 16 := hit 28 19 a28
    have h21 : flag K 21 ≤ flag K 20 := hit 28 21 a28
    have h22 : flag K 22 ≤ flag K 20 := hit 28 22 a28
    have h25 : flag K 25 ≤ flag K 24 := hit 28 25 a28
    have h26 : flag K 26 ≤ flag K 24 := hit 28 26 a28
    unfold five3 five2 five1
    omega
  simp [five3,flag,a7,a11,a13,a14,a19,a21,a22,a25,a26,a28]

theorem five_net {K : List Nat} (m : Meet K) :
    five3 K ≤ five2 K + 3 ∧ five3 K ≤ five2 K + 2 + five1 K := by
  have := five_inc m
  have := five_anchor m
  omega

theorem five_quad_cap (K : List Nat) : five4 K ≤ 5 := by
  have h15 := flag_small K 15
  have h23 := flag_small K 23
  have h27 := flag_small K 27
  have h29 := flag_small K 29
  have h30 := flag_small K 30
  unfold five4
  omega

#print axioms upper5
#print axioms five_net
end
end H7Triangle

