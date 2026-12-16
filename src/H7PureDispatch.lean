import H7PureGreedy
import H7PositiveBridge
import H7FourProduce

/-! A partial true-family endpoint, not the unrestricted H7 theorem.
Any finite list of distinct pure events with specified common-center
flowers can be paid by distinct rank-four-vertex / flower slots. -/
namespace H7PureDispatch
open FranklGenerators H7Exchange H7RankCap H7OrderedMargins H7TripleBridge
open H7PetalSlots H7FourProduce H7PositiveBridge H7PureGreedy
universe u
variable {α : Type u} {F : Region α → Prop}
variable {L : List (Region α)} {G : List α} {r : Rep α}
variable {I : List (Event α)} {W : FlowerOf α} {c : Center α}

theorem fresh (f : Family F L) (stars : Stars F) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (fixed : Fixed F r) : FreshFamily F r := by
  intro p a i j M E b menu
  have large := produce (arrange b) f stars bot cap ng all (terms b)
    b.target b.depth b.minimum b.core
  exact fresh_of_positive f stars bot cap ng all b fixed menu large

theorem dispatch (f : Family F L) (stars : Stars F) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (fixed : Fixed F r)
    (valid : ∀ e ∈ I, Pure F W c e) (nd : I.Nodup) :
    ∃ pay, Dispatches F r W I pay :=
  greedy f bot cap (fresh f stars bot cap ng all fixed) valid nd

#check dispatch
#print axioms fresh
#print axioms dispatch
end H7PureDispatch
