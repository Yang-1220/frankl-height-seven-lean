import H7TriangleCrown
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


structure Five (F : Region α → Prop) (a b c i j : α) : Prop where
  nd : [a,b,c,i,j].Nodup
  ci : Crown F a b c i
  cj : Crown F a b c j
  aij : Rank F [a,i,j] 4
  bij : Rank F [b,i,j] 4
  cij : Rank F [c,i,j] 4
  abij : Rank F [a,b,i,j] 6
  acij : Rank F [a,c,i,j] 6
  bcij : Rank F [b,c,i,j] 5
  no : ∀ T, F T → Incl (labels [a,b,c,i,j]) T → False
end
end H7Triangle
