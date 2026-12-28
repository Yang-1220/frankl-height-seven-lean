import H7ResidualGreedy
import H7MixedFresh

/-! A single injective placement for ALL residual events, using the
terminal, one-lift and two-lift cases at the same interface. -/
namespace H7ResidualDispatch
open FranklGenerators H7Exchange H7RankCap H7OrderedMargins H7PetalSlots
open H7PureGreedy H7ResidualGreedy
universe u
variable {α : Type u} {F : Region α → Prop}
variable {L : List (Region α)} {G : List α}
variable {W : FlowerOf α} {r : Rep α} {I : List (Event α)}

def AnyPetal (_ _ : α) : Prop := True

theorem all (f : Family F L) (stars : Stars F) (bot : F zero) (u : Unique F)
    (cap : Cap F 6) (ng : G.Nodup) (ground : ∀ x, x ∈ G) (fixed : Fixed F r)
    (valid : ∀ e ∈ I, Outflow F W AnyPetal e) (nd : I.Nodup) :
    ∃ pay, Dispatches F r W I pay := by
  apply dispatch f stars bot u _ valid nd
  intro p a i j M E b _ menu
  exact H7Mixed.fresh f stars bot cap ng ground fixed b menu
#print axioms all
end H7ResidualDispatch
