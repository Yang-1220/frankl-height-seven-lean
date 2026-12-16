import H7PetalKernel
import H7FourBase
import H7CubicExclusion
import H7TripleBridge

/-! Every required escape holds without internal-transfer protection.
All four-terminal and seven-terminal scores are consequences, not inputs. -/
namespace H7PetalFinal
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel H7FourBase
open H7TripleBridge
universe u
variable {α : Type u} {F : Region α → Prop} {B : Alphabet α} {s : Schedule α}
variable {M : Region α} {L : List (Region α)} {G J : List α} {p a i j : α}

theorem escape (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (fm : F M) (d : Depth F (pair F B.p B.a) 4) (m : Minimum F (pair F B.p B.a) M [B.x,B.y])
    (core : pair F B.x B.y B.a) (roots : Roots F B) : PetalEscape F B := by
  rcases petal_or_obstruction f bot stars cap fm d m core roots with yes|⟨i,j,t,q⟩
  · exact yes
  · let Q : Quad α := ⟨B.p,i,j,t,q.nd⟩
    exact False.elim (forbid Q f stars bot cap ng all q.terms q.pij q.pjt q.pit q.ij q.it q.jt)

theorem no_cubic (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (roots : Roots F B) (event : CubicEvent F B M) : False :=
  H7CubicExclusion.exclude f bot cap ng all stars roots
    (escape f stars bot cap ng all event.target event.depth event.minimum event.core roots) event

theorem no_triple (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (b : Base F M p a i j) (t : Triple F p a i j s J) : False := by
  obtain ⟨B,roots,event⟩ := assemble b f bot cap t
  exact no_cubic f stars bot cap ng all roots event

#check no_triple
#print axioms escape
#print axioms no_cubic
#print axioms no_triple
end H7PetalFinal
