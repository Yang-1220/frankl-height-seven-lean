import H7ThreeSurplus
import H7PrivateCount

/-! At any high target the only possible negative wallet is a private
rank-five base share. The private bound is applied to the list of
actual negative wallets, not an assumed transversal. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}

open H7Line
variable {rate : Region α → α → Int}

variable {u : Sheet α} {f : Region α → Sheet α}


def losers (L : List (Region α)) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) (M : Region α) :=
  select L (fun E => spare L S g f M E < 0)

theorem losen : E ∈ losers L S g f M ↔ E ∈ L ∧ spare L S g f M E < 0 := selected

theorem Book.net (q : Book (real L) S g f)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (fm : real L M) (fe : real L E) :
    -share L S (f E) E M ≤ spare L S g f M E := by
  have := q.paid s nd p lines fm fe
  unfold spare toll
  omega

theorem Book.negative (q : Book (real L) S g f)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (fm : real L M)
    (h : E ∈ losers L S g f M) :
    ¬ Depth (real L) (core (real L) M) 2 ∧ Cover (real L) E M ∧
      (∃ z ∈ S, M z ∧ ¬ E z) ∧ ∀ z ∈ S, M z → ¬ E z → Private (real L) M E z := by
  obtain ⟨fe,neg⟩ := losen.mp h
  have low := q.net s nd p lines fm fe
  have pos : share L S (f E) E M ≠ 0 := by omega
  obtain ⟨dm,cv,none,small,gapPos⟩ := base_cover (q E fe) s fm pos
  have m := ((q M fm).high dm).1
  have nu : posted (real L) g E M (f E) = [] := by simp [posted,pick,none]
  have sc : share L S (f E) E M ≤ 6 := share_cap.2
  unfold spare toll at neg
  rw [nu,m] at neg
  simp only [List.length_nil] at neg
  have empty : bank L S g [] M E < 1 := by omega
  have keep : Incl (core (real L) M) (core (real L) E) := by
    apply Classical.byContradiction; intro bad
    obtain ⟨H,_,v⟩ := recovery_exists s.good cv bad
    have w : Stash (real L) M E H := Or.inl v
    have := w.bank_plain s nd lines
    omega
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp gapPos
  refine ⟨fun d => small (lift_rank d (core_closed s.good cv.low) keep),
    cv,⟨z,gapped.mp hz⟩,?_⟩
  intro t ts mt et
  rcases either cv mt et with v | v
  · exact v
  have h' : 0 < (pick S (Shared (real L) M E)).length :=
    List.length_pos_iff_exists_mem.mpr ⟨t,picked.mpr ⟨ts,v⟩⟩
  have b : ((pick S (Shared (real L) M E)).length : Int) ≤ bank L S g [] M E :=
    wallet_shared price_valid cv
  omega

theorem Book.tall (q : Book (real L) S g f)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (fm : real L M)
    (dk : Depth (real L) (core (real L) M) 2) :
    ∀ E ∈ L, 0 ≤ spare L S g f M E := by
  intro E fe
  exact Int.le_of_not_gt (fun n =>
    (q.negative s nd p lines fm (losen.mpr ⟨fe,n⟩)).1 dk)

theorem losses_bound {t : Int}
    (h : ∀ E ∈ losers L S g f M, t ≤ spare L S g f M E) :
    t * ((losers L S g f M).length : Int) ≤ mass L (spare L S g f M) := by
  unfold losers
  rw [← tally]
  apply mass_le
  intro E fe
  split
  · next n => exact h E (losen.mpr ⟨fe,n⟩)
  · omega

theorem Book.private_bound (q : Book (real L) S g f)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (fm : real L M)
    (dk : Depth (real L) (core (real L) M) r) :
    (losers L S g f M).length + r ≤ 6 ∧
    ((∃ x ∈ S, core (real L) M x) → (losers L S g f M).length = 5 →
      ∀ E ∈ losers L S g f M, (gap S M E).length ≤ 2) :=
  private_count s p fm (nd.sublist List.filter_sublist)
    (fun _ h => (q.negative s nd p lines fm h).2) dk

theorem Book.small_high (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (dm : Depth (real L) M 6)
    (small : ¬ Depth (real L) (core (real L) M) 2) :
    0 ≤ surplus L S g f M := by
  have fm := depth_closed _ dm
  have nd := rows.nodup
  have hi := q.high_bound rows s p dm
  have bound : -6 * ((losers L S g f M).length : Int) ≤ mass L (spare L S g f M) := by
    apply losses_bound
    intro E he
    have a := q.net s nd p lines fm (losen.mp he).1
    have b : share L S (f E) E M ≤ 6 := share_cap.2
    omega
  have out := three_exterior rows weak s p fm
  by_cases pos : 0 < (pick S (core (real L) M)).length
  · obtain ⟨one,k⟩ := small_core s p fm small pos
    obtain ⟨x,hx,kx⟩ := k
    obtain ⟨limit,extreme⟩ := q.private_bound s nd p lines fm (point_core_depth s fm kx)
    by_cases five : (losers L S g f M).length = 5
    · by_cases tight : (ext S M).length = 3
      · have fix : -4 * ((losers L S g f M).length : Int) ≤ mass L (spare L S g f M) := by
          apply losses_bound
          intro E he
          have cv := (q.negative s nd p lines fm he).2.1
          have price4 := (share_low (u := f E) cv tight).1 (extreme ⟨x,hx,kx⟩ five E he)
          have := q.net s nd p lines fm (losen.mp he).1
          omega
        omega
      · omega
    · omega
  · have lim := (q.private_bound s nd p lines fm (Depth.base (core_closed s.good fm))).1
    omega

theorem Book.line_high (q : Book (real L) S g f)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L)) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (dm : Depth (real L) M 6)
    (dk : Depth (real L) (core (real L) M) 2)
    (lo : ¬ Depth (real L) (core (real L) M) 3) :
    0 ≤ surplus L S g f M := by
  have fm := depth_closed _ dm
  have a := mass_nn (q.tall s rows.nodup p lines fm dk)
  have b := p.thin _ (show Line (real L) (core (real L) M) from
    ⟨core_closed s.good fm,dk,at_most lo⟩)
  have c := three_exterior rows weak s p fm
  have := q.high_bound rows s p dm
  omega

#check Book.small_high
#print axioms Book.negative
#print axioms Book.private_bound
#print axioms Book.small_high
#print axioms Book.line_high
end
end H7Three
