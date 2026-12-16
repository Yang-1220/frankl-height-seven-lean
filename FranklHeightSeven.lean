import H7SourceIsolated
import H7ThreeIsolated
import H7TriangleFinal
import H7SixFinal

/-!
# Strict majority through seven nonempty members of a chain

Sets are predicates on an arbitrary type. The family is finite and
nonempty, has no repetitions, has no empty member, and is closed under
binary union. No finiteness assumption on sets or ambient type is used.
-/
namespace FranklHeightSeven
open FranklGenerators H7Saturation H7Exchange H7Profile H7ReducedRows
open H7Three H7QTwo H7Core H7RankCap
universe u

/-- The only finite reduced-model obligation, with the geometry
obstructions proved inside this application. -/
theorem impossible_model {β : Type} {L : List (Region β)} {G : List β}
    (rows : Rows L 6) (weak : Weak L) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) : False := by
  apply H7Three.no_isolated rows weak bottom atoms pc
  · intro M mm
    exact H7Triangle.no_triangle rows weak bottom atoms pc ng all mm
  · intro M mm dk S p
    exact H7SixCore.core_five rows weak bottom atoms pc mm dk p

/-- A finite union-closed family with at most seven nonempty members
on any chain, and with no empty set, has a strict-majority element. -/
theorem strict_majority {α : Type u} (G : List (α → Prop))
    (hne : G ≠ []) (hd : G.Nodup)
    (hmember : ∀ A ∈ G, ∃ x, A x)
    (hunion : ∀ A ∈ G, ∀ B ∈ G, (fun x => A x ∨ B x) ∈ G)
    (hheight : NoEight (fun R => R ∈ G)) :
    ∃ x, G.length < 2 * occ (fun y A => A y) G x := by
  apply H7SourceIsolated.strict_of_isolated _ G hne hd hmember hunion hheight
  intro β L T rows weak bottom atoms pc ng all
  exact impossible_model rows weak bottom atoms pc ng all

open Classical in
/-- The same result in the primitive predicate/list language, so that
no project-specific predicate is needed to read its type. -/
theorem predicate_majority {α : Type u} (G : List (α → Prop))
    (hne : G ≠ []) (hd : G.Nodup)
    (hmember : ∀ A ∈ G, ∃ x, A x)
    (hunion : ∀ A ∈ G, ∀ B ∈ G, (fun x => A x ∨ B x) ∈ G)
    (hheight : ∀ A B C D E F H K : α → Prop,
      A ∈ G → B ∈ G → C ∈ G → D ∈ G → E ∈ G → F ∈ G → H ∈ G → K ∈ G →
      ((∀ x, A x → B x) ∧ A ≠ B) →
      ((∀ x, B x → C x) ∧ B ≠ C) →
      ((∀ x, C x → D x) ∧ C ≠ D) →
      ((∀ x, D x → E x) ∧ D ≠ E) →
      ((∀ x, E x → F x) ∧ E ≠ F) →
      ((∀ x, F x → H x) ∧ F ≠ H) →
      ((∀ x, H x → K x) ∧ H ≠ K) → False) :
    ∃ x, G.length < 2 * G.countP (fun A => decide (A x)) :=
  strict_majority G hne hd hmember hunion hheight

end FranklHeightSeven
set_option pp.fullNames true
#check FranklHeightSeven.strict_majority
#check FranklHeightSeven.predicate_majority
#print axioms FranklHeightSeven.impossible_model
#print axioms FranklHeightSeven.strict_majority
#print axioms FranklHeightSeven.predicate_majority
