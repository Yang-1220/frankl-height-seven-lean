import H7TriangleBase

/-! Every nonempty two-toggle layer contains an empty or singleton minimum
trace. No rank hypothesis on a triple or on a retained set is required. -/
namespace H7Triangle
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Branches H7Ordered
open H7OrderedBasis H7OrderedMargins H7Leaf Classical
noncomputable section
universe ℓ
variable {α : Type ℓ} {F : Region α → Prop} {L H : List (Region α)} {G : List α}
variable {s : Schedule α} {S : Region α} {u v : α}

theorem double_floor (ctx : World F L G) (ne : u ≠ v)
    (ex : Exact F s S (labels [u,v]) H) :
    Active F s S zero (labels [u,v]) ∨ ∃ x, S x ∧ Active F s S (labels [x]) (labels [u,v]) := by
  obtain ⟨W,m⟩ := List.exists_mem_of_ne_nil H ex.2.1
  rcases min_pair_cases ctx.toSystem ne (ctx.terms _) ((ex.2.2 W).mp m)
    with empty | ⟨x,mem,_,_,live⟩
  · exact Or.inl empty
  · exact Or.inr ⟨x,mem,live⟩

set_option pp.fullNames true
#check double_floor
#print axioms double_floor
end
end H7Triangle
