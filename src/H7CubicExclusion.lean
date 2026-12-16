import H7MaskNormalize
import H7MaskAssembly
import H7ZeroLayer

/-! Conditional geometric exclusion on the original arbitrary finite list
of rows. The four-terminal production of an event and PetalEscape are NOT
conclusions of this theorem. No seven-letter mask hypothesis remains. -/
namespace H7CubicExclusion
open FranklGenerators H7Exchange H7RankCap H7OrderedMargins H7MaskMap
open H7MaskSingle H7MaskNormalize H7MaskAssembly H7ZeroLayer
universe u
variable {α : Type u} {F : Region α → Prop} {B : Alphabet α}
variable {M : Region α} {G : List α} {L : List (Region α)}

theorem exclude (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (stars : Stars F)
    (roots : Roots F B) (escape : PetalEscape F B) (event : CubicEvent F B M) : False := by
  obtain ⟨g,mm,sx,sy⟩ := normalized f bot cap roots.2.2.1 event
  let q : ZeroData g :=
    ⟨M,event.target,mm,sx,sy,bot,roots,escape,event.cubic⟩
  exact cubic_with_zero g escape roots f bot stars ng all
    (fun _ _ ex => zero_layer q ex)

#check exclude
#print axioms exclude
end H7CubicExclusion
