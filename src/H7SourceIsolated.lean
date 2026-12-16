import H7Gateway
import H7LeafFinal
import H7SaturationRank

namespace H7SourceIsolated
open H7Profile FranklGenerators H7Exchange H7RankCap
open H7OrderedMargins H7DeepSlice H7Forced H7ResidualGreedy H7ReducedRows
open H7Saturation H7Gateway Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)} {G : List α}

/-- The weak hypotheses in the ordered and incidence ledgers use opposite
filters on the very same family; no top or other row is inserted. -/
theorem weak_bridge (w : H7OrderedMargins.Weak L) : H7Saturation.Weak L := by
  intro x
  have p := H7Leaf.off_add L x
  have t := w x
  omega

theorem isolated (r : Reduced F L G) :
    Rows L 6 ∧ H7Saturation.Weak L ∧ zero ∈ L ∧ (∀ x, labels [x] ∈ L) ∧
    PairCap (real L) 3 ∧ G.Nodup ∧ (∀ x, x ∈ G) := by
  have e : F = real L := funext fun D => propext (r.family.exactRows D).symm
  subst F
  have proper : top ∉ L := by
    intro h
    obtain ⟨x,no⟩ := r.proper top h
    exact no trivial
  exact ⟨⟨r.family.nd,proper,r.family.meets,r.cap⟩,weak_bridge r.family.weak,
    r.bottom,H7Leaf.singleton_rows r.family r.stars r.bottom r.cap r.pc r.nd r.all,
    r.pc,r.nd,r.all⟩

/-- Necessity, not an assumed reduction: every counterexample on any
ambient type gives the actual singleton-row model used in the last ledger. -/
theorem counterexample (A : List (Region α)) (hne : A ≠ []) (hd : A.Nodup)
    (nonempty : ∀ D ∈ A, ∃ x, D x)
    (unions : ∀ D ∈ A, ∀ E ∈ A, (fun x => D x ∨ E x) ∈ A)
    (height : NoEight (fun D => D ∈ A))
    (weak : ∀ x, 2 * occ (fun y D => D y) A x ≤ A.length) :
    ∃ (β : Type) (L : List (Region β)) (G : List β),
      Rows L 6 ∧ H7Saturation.Weak L ∧ zero ∈ L ∧ (∀ x, labels [x] ∈ L) ∧
      PairCap (real L) 3 ∧ G.Nodup ∧ (∀ x, x ∈ G) := by
  obtain ⟨β,F,L,G,r⟩ := H7Gateway.counterexample A hne hd nonempty unions height weak
  exact ⟨β,L,G,isolated r⟩

/-- The one remaining proof input is explicit. -/
theorem strict_of_isolated
    (step : ∀ {β : Type} {L : List (Region β)} {G : List β},
      Rows L 6 → H7Saturation.Weak L → zero ∈ L → (∀ x, labels [x] ∈ L) →
      PairCap (real L) 3 → G.Nodup → (∀ x, x ∈ G) → False)
    (A : List (Region α)) (hne : A ≠ []) (hd : A.Nodup)
    (nonempty : ∀ D ∈ A, ∃ x, D x)
    (unions : ∀ D ∈ A, ∀ E ∈ A, (fun x => D x ∨ E x) ∈ A)
    (height : NoEight (fun D => D ∈ A)) :
    ∃ x, A.length < 2 * occ (fun y D => D y) A x := by
  apply H7Gateway.strict_of_reduced _ A hne hd nonempty unions height
  intro β F L G r
  obtain ⟨rows,weak,bot,atoms,pc,ng,all⟩ := isolated r
  exact step rows weak bot atoms pc ng all

end
end H7SourceIsolated
#check H7SourceIsolated.counterexample
#check H7SourceIsolated.strict_of_isolated
#print axioms H7SourceIsolated.counterexample
#print axioms H7SourceIsolated.strict_of_isolated

