import H7TriangleReduction
import H7TriangleFive

/-! Public-to-the-ledger interface for the rank-four triangle obstruction.
No transversal hypothesis or claim about the full primal theorem. -/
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


theorem no_triangle (rows : Rows L 6) (weak : H7Saturation.Weak L)
    (bottom : zero ∈ L) (atoms : ∀ x, labels [x] ∈ L)
    (pc : PairCap (real L) 3) (ng : G.Nodup) (all : ∀ x, x ∈ G) (mm : M ∈ L) :
    ¬ H7Three.TriangleAt (real L) M := by
  intro tri
  have ctx := make_world rows weak bottom atoms pc ng all
  obtain ⟨_,_,_,_,_,q⟩ := triangle_to_five ctx mm tri
  exact no_five ctx q

#check no_triangle
#print axioms no_triangle
end
end H7Triangle
