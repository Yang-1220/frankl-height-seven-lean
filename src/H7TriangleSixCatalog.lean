import H7TriangleSixMap
import H7TriangleSixGeometry

/-! The six-coordinate catalogue. Only this 64-value arithmetic implication
is checked by kernel evaluation; arbitrary actual layers are transported
by the ordered margin identity. -/
namespace H7Triangle
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Branches H7Ordered
open H7OrderedBasis H7OrderedMargins H7Leaf Classical
noncomputable section
universe ℓ
variable {α : Type ℓ} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B M N : Region α}
variable {p a b c d e i j h k t u v w x y z : α} {r n : Nat}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


def gains6 (K : List Nat) :=
  flag K 29 + flag K 45 + flag K 30 + flag K 46 + flag K 51 + flag K 53 + flag K 57 + flag K 23 + flag K 27 + flag K 39 + flag K 43 +
    2*(flag K 55 + flag K 59 + flag K 61) + flag K 15 + 2*flag K 31 + 2*flag K 47 + 3*flag K 63

def costs6 (K : List Nat) :=
  3*flag K 0 + 2*(flag K 1 + flag K 2 + flag K 4 + flag K 8 + flag K 16 + flag K 32) +
    flag K 3 + flag K 5 + flag K 6 + flag K 9 + flag K 10 + flag K 12 + flag K 17 + flag K 18 + flag K 20 + flag K 24 + flag K 33 + flag K 34 + flag K 36 + flag K 40 + flag K 48

theorem catalog :
    ∀ k : Fin 64, 0 < net 6 k.val →
      (k.val.testBit 4 = true → k.val.testBit 5 = true → k.val.testBit 0 = true) →
      k.val ∈ [29,45,30,46,51,53,57,23,27,39,43,55,59,61,15,31,47,63] := by decide

theorem upper6 (q : Cone F a b c d i j) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    let K := box [a,b,c,d,i,j] H
    total (price (votes [a,b,c,d,i,j])) H ≤ 2*((gains6 K : Int) - costs6 K) := by
  intro K
  have pos : ∀ W∈H, 0 < price (votes [a,b,c,d,i,j]) W →
      encode [a,b,c,d,i,j] W ∈ [29,45,30,46,51,53,57,23,27,39,43,55,59,61,15,31,47,63] := by
    intro W m h
    have ac := (ex.2.2 _).mp m
    obtain ⟨g⟩ := ac
    have dep := g.contains ones
    have imp : W i → W j → W a := by
      intro wi wj
      have hit := pair_le (g.real ones) (dep _ wi) (dep _ wj) _ q.hit
      exact g.trace ones ▸ (show proj (labels [a,b,c,d,i,j]) (g.run ones) a from ⟨by simp [labels],hit⟩)
    apply catalog ⟨encode [a,b,c,d,i,j] W,encode_lt _ _⟩
    · rw [vote_score] at h
      exact h
    · simp only [test_tail,test_head,decide_eq_true_eq]
      exact imp
  have hi : total (price (votes [a,b,c,d,i,j])) H ≤
    ((2 * flag K 29 + (2 * flag K 45 + (2 * flag K 30 + (2 * flag K 46 + (2 * flag K 51 + (2 * flag K 53 + (2 * flag K 57 + (2 * flag K 23 + (2 * flag K 27 + (2 * flag K 39 + (2 * flag K 43 + (4 * flag K 55 + (4 * flag K 59 + (4 * flag K 61 + (2 * flag K 15 + (4 * flag K 31 + (4 * flag K 47 + (6 * flag K 63 + (0)))))))))))))))))) : Nat) : Int) -
    ((6 * flag K 0 + (4 * flag K 1 + (4 * flag K 2 + (2 * flag K 3 + (4 * flag K 4 + (2 * flag K 5 + (2 * flag K 6 + (4 * flag K 8 + (2 * flag K 9 + (2 * flag K 10 + (2 * flag K 12 + (4 * flag K 16 + (2 * flag K 17 + (2 * flag K 18 + (2 * flag K 20 + (2 * flag K 24 + (4 * flag K 32 + (2 * flag K 33 + (2 * flag K 34 + (2 * flag K 36 + (2 * flag K 40 + (2 * flag K 48 + (0)))))))))))))))))))))) : Nat) : Int) :=
    vote_local ex [29,45,30,46,51,53,57,23,27,39,43,55,59,61,15,31,47,63] [0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48] (by decide) pos
  unfold gains6 costs6
  omega



#print axioms upper6
end
end H7Triangle
