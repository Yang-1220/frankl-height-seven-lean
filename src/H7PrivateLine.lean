import H7PrivateBase

/-! Any saturated line supplies strict local credit. If none exists,
selection is the entire active type. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo H7Line Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {M : Region α} {S : List α} {x y : α}

theorem line_thin (p : Selection F S)
    (thin : ∀ D, Line F D → (pick S D).length ≤ 2) : ∀ x, x ∈ S := by
  intro a
  apply Classical.byContradiction
  intro out
  obtain ⟨D,d,_,sat⟩ := p.three out
  have := thin D d
  omega

theorem line_single_cover (s : System F) (l : Line F M) (mx : M x)
    (my : M y) (ne : y ≠ x) : Cover F (labels [x]) M := by
  have xx : labels [x] x := by simp [labels]
  have lt : Proper (labels [x]) M := by
    constructor
    · intro z hz
      have e : z = x := by simpa [labels] using hz
      exact e.symm ▸ mx
    · intro e
      have yy : labels [x] y := e.symm ▸ my
      exact ne (by simpa [labels] using yy)
  refine ⟨s.atoms _,l.closed,lt,?_⟩
  intro B fb xb bm
  have d := Depth.next (Depth.base s.bottom) (s.atoms x)
    ⟨fun _ t => False.elim t,fun e => (show zero x from e.symm ▸ xx)⟩
  have := l.high _ (Depth.next (Depth.next d fb xb) l.closed bm)
  omega

theorem line_strict (s : System (real L)) (p : Selection (real L) S)
    (ℓ : Line (real L) M) (sat : (pick S M).length = 3) : 0 < residual L S M := by
  have nd : (pick S M).Nodup := p.nd.sublist List.filter_sublist
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (pick S M).length by omega)
  have n : 2 ≤ ((pick S M).erase z).length := by
    rw [List.length_erase_of_mem hz]; omega
  obtain ⟨a,b,ha,hb,ab⟩ := two_in (nd.erase z) n
  obtain ⟨az,ma⟩ := nd.mem_erase_iff.mp ha
  obtain ⟨bz,mb⟩ := nd.mem_erase_iff.mp hb
  have mz := (picked.mp hz).2
  have ca := line_single_cover s ℓ (picked.mp ma).2 mz az.symm
  have cb := line_single_cover s ℓ (picked.mp mb).2 mz bz.symm
  have diff : labels [b] ≠ labels [a] := by
    intro e
    have ba : labels [b] a := e.symm ▸ (show labels [a] a by simp [labels])
    exact ab (by simpa [labels] using ba)
  have share : Shared (real L) M (labels [a]) z :=
    ⟨mz,by simp [labels,Ne.symm az],_,cb,diff,by simp [labels,Ne.symm bz]⟩
  have two := shared_many ca share
  have one : 1 ≤ extra L M z := by unfold extra; omega
  have enough := mass_at (f:=extra L M) nd hz (fun _ _ => by unfold extra; omega)
  have more : 0 ≤ mass (pick S M) (free L M) :=
    mass_nn (fun _ _ => by unfold free; omega)
  have empty : pick S (core (real L) M) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    have := ℓ.high _ (core_point_depth s ℓ.closed (picked.mp h).2)
    omega
  unfold residual
  rw [empty,List.length_nil]
  omega

end
end H7Three
#check H7Three.line_strict
#check H7Three.line_thin
#print axioms H7Three.line_strict
#print axioms H7Three.line_thin

