import H7RankFourPriority

/-! Rank-four branch excluded for actual omission rows. This terminal
reduction is a component of H7, not a proof of the original conjecture. -/
namespace H7RankFourFinal
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7PetalSlots H7PureGreedy H7ResidualGreedy
open H7RankFourAccounts H7RankFourClaims H7RankFourPriority
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {G : List α} {A : Region α}

theorem no_vertex (f : Family F L) (stars : Stars F) (bot : F zero) (u : Unique F)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G) (v : Vertex F A) : False := by
  obtain ⟨r,s⟩ := supply f bot stars u cap v
  obtain ⟨I,W,nd,valid,counts⟩ := classify f bot cap s
  obtain ⟨pay,disp⟩ := H7ResidualDispatch.all f stars bot u cap ng all s.fixed valid nd
  have thin : Thin F W I := fun _ m => flower_rank f bot stars (valid _ m)
  apply impossible f bot s v (Claim F I W pay)
    (fun _ _ _ => claim_unique u disp thin)
  intro e hi
  rcases counts e hi with ⟨h,lo,act,kind⟩|mem
  · exact ⟨h,lo,act,kind.imp_right Or.inl⟩
  · exact routed_paid disp thin mem

theorem rank_three (f : Family F L) (stars : Stars F) (bot : F zero) (u : Unique F)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G) : PairCap F 3 := by
  intro x y ne _ n dep
  by_cases d : n ≤ 3
  · exact d
  have v : Vertex F (pair F x y) := ⟨shorten dep (by omega : 4 ≤ n),x,y,ne,rfl⟩
  exact False.elim (no_vertex f stars bot u cap ng all v)

#check rank_three
#print axioms no_vertex
#print axioms rank_three
end H7RankFourFinal
