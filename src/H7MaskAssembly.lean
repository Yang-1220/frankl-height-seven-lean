import H7MaskSingle

/-! Reassemble ordered active layers into the exact column contradiction.
No estimate on any nonempty index is assumed. -/
namespace H7MaskAssembly
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer H7MaskSingle Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {B : Alphabet α}
variable {U : Region α} {H L : List (Region α)} {G J : List α}

theorem supported_seven (B : Alphabet α) :
    ∀ z ∈ seven B.p B.a B.x B.y B.u B.v B.w, retained B z.1 := by
  intro z mem
  simp only [seven,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [retained,labels,alphabet]

theorem enumerate (ng : G.Nodup) (all : ∀ x, x ∈ G) (U : Region α) :
    ∃ J : List α, J.Nodup ∧ U = labels J := by
  refine ⟨G.filter (fun x => decide (U x)),ng.sublist List.filter_sublist,?_⟩
  funext x
  simp [labels,all x]

theorem lower_allowance (F : Region α → Prop) (s : Schedule α) (B : Alphabet α)
    (U : Region α) :
    -(if U = zero then 1 else 0) ≤ lossBound F s (retained B) B.u B.v B.w U := by
  have hu := bonus_pos F s (retained B) B.u U
  have hv := bonus_pos F s (retained B) B.v U
  have hw := bonus_pos F s (retained B) B.w U
  unfold lossBound
  omega

theorem upper_nonzero (g : Geometry F B) (esc : PetalEscape F B)
    (roots : Roots F B) (first : First F s (retained B))
    (ex : Exact F s B U H) (ne : U ≠ zero)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) :
    total (price (coins B)) H ≤ lossBound F s (retained B) B.u B.v B.w U := by
  have allow := lower_allowance F s B U
  simp only [ne,ite_false,Int.neg_zero] at allow
  obtain ⟨J,nd,rfl⟩ := enumerate ng all U
  match J with
  | [] => exact False.elim (ne (by funext x; simp [labels,zero]))
  | [h] => exact single_layer g esc roots first ex
  | [b,h] =>
    have diff : b ≠ h := by simpa using nd
    exact Int.le_trans (double_layer g ex diff) allow
  | _::_::_::_ => exact Int.le_trans (high_layer g ex nd (by simp)) allow

theorem cubic_with_zero (g : Geometry F B) (esc : PetalEscape F B) (roots : Roots F B)
    (f : Family F L) (bot : F zero) (stars : Stars F)
    (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (zero_score : ∀ (s : Schedule α) (H : List (Region α)),
      Exact F s B zero H → total (price (coins B)) H < 0) : False := by
  apply forbid_seven f bot stars ng all (supported_seven B)
  intro s first U H nd mem ne
  have ex : Exact F s B U H := ⟨nd,ne,mem⟩
  by_cases eq : U = zero
  · subst U
    have neg := zero_score s H ex
    have allow := lower_allowance F s B zero
    simp only [ite_true] at allow
    change total (price (coins B)) H ≤ _
    omega
  · exact upper_nonzero g esc roots first ex eq ng all

#print axioms upper_nonzero
#print axioms cubic_with_zero
end
end H7MaskAssembly
