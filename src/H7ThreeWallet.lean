import H7ThreeBank

/-! Aggregate cover and direct wallets including all sources and all
marked labels. Inequalities are for the actual lists, in half-units. -/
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


def balance (L : List (Region α)) (marks : List α) (rate : Region α → α → Int)
    (M E : Region α) (z : α) :=
  shareCell (real L) M E z + directCell (real L) marks rate M E z +
    mass L (fun H => backCell (real L) marks rate M E H z)

def wallet (L : List (Region α)) (S marks : List α) (rate : Region α → α → Int)
    (M E : Region α) :=
  mass S (balance L marks rate M E)

theorem balance_nn (d : Rates rate) : 0 ≤ balance L marks rate M E z := by
  have a : 0 ≤ shareCell (real L) M E z := by unfold shareCell; split <;> omega
  have b : 0 ≤ directCell (real L) marks rate M E z := Direct_nn d
  have c : 0 ≤ mass L (fun H => backCell (real L) marks rate M E H z) :=
    mass_nn (fun _ _ => Back_nn d)
  unfold balance; omega

theorem wallet_nn (d : Rates rate) : 0 ≤ wallet L S marks rate M E :=
  mass_nn (fun _ _ => balance_nn d)

theorem balance_bound (s : System (real L)) (nd : L.Nodup) (d : Rates rate)
    (ok : Marked (real L) S M marks) (z : α) :
    (if z ∈ marks then 2 else 0) + mass L (fun E => balance L marks rate M E z) ≤
      if M z then 2 * extra L M z + 2 * free L M z else 0 := by
  have a := share_bound z L M
  have b := noncover_bound s nd d ok z
  rw [mass_add] at b
  unfold balance
  rw [mass_add,mass_add,swap L L (fun E H => backCell (real L) marks rate M E H z)]
  by_cases mz : M z
  · rw [ite_eq_left mz] at a b ⊢
    omega
  · rw [ite_eq_right mz] at a b ⊢
    omega

theorem Marked.mass (ok : Marked F S M marks) (p : Selection F S) :
    H7Line.mass S (fun z => if z ∈ marks then 2 else 0) = 2 * marks.length := by
  have a : marks ⊆ select S (fun z => z ∈ marks) := by
    intro z hz
    obtain ⟨H,u⟩ := ok.2 z hz
    exact selected.mpr ⟨u.1,hz⟩
  have b : select S (fun z => z ∈ marks) ⊆ marks := fun _ hz => (selected.mp hz).2
  have c := ok.1.length_le_of_subset a
  have n : (select S (fun z => z ∈ marks)).Nodup := p.nd.sublist List.filter_sublist
  have e := n.length_le_of_subset b
  have eq : (select S (fun z => z ∈ marks)).length = marks.length := by omega
  rw [← eq,← tally]
  apply mass_eq
  intro z _
  by_cases hz : z ∈ marks <;> simp [hz]

theorem wallet_bound (s : System (real L)) (nd : L.Nodup) (d : Rates rate)
    (ok : Marked (real L) S M marks) (p : Selection (real L) S) :
    2 * (marks.length : Int) + mass L (wallet L S marks rate M) ≤
      2 * (residual L S M + (pick S (core (real L) M)).length) := by
  have le := mass_le (Y := S) (fun z _ => balance_bound s nd d ok z)
  rw [mass_add,ok.mass p,swap S L (fun z E => balance L marks rate M E z)] at le
  have r : mass S (fun z => if M z then 2 * extra L M z + 2 * free L M z else 0) =
      2 * (residual L S M + (pick S (core (real L) M)).length) := by
    rw [filtered S M (fun z => 2 * extra L M z + 2 * free L M z),mass_add,mass_mul,mass_mul]
    change 2 * mass (pick S M) (extra L M) + 2 * mass (pick S M) (free L M) = _
    unfold residual
    omega
  rw [r] at le
  exact le

theorem balance_share (d : Rates rate) (cv : Cover (real L) E M)
    (u : Shared (real L) M E z) : 1 ≤ balance L marks rate M E z := by
  have a : shareCell (real L) M E z = 1 := ite_eq_left ⟨cv,u⟩
  have b : 0 ≤ directCell (real L) marks rate M E z := Direct_nn d
  have c : 0 ≤ mass L (fun H => backCell (real L) marks rate M E H z) :=
    mass_nn (fun _ _ => Back_nn d)
  unfold balance; omega

theorem balance_back (d : Rates rate) (nd : L.Nodup) (v : Stash (real L) M E H)
    (nz : z ∉ marks) (mz : M z) (ez : ¬ E z) :
    2 - rate H z ≤ balance L marks rate M E z := by
  have a : 0 ≤ shareCell (real L) M E z := by unfold shareCell; split <;> omega
  have b : 0 ≤ directCell (real L) marks rate M E z := Direct_nn d
  have h : H ∈ L := v.elim (fun r => r.low) (fun r => r.closed)
  have c := mass_at (f := fun R => backCell (real L) marks rate M E R z)
    nd h (fun _ _ => Back_nn d)
  have eq : backCell (real L) marks rate M E H z = 2 - rate H z :=
    ite_eq_left ⟨nz,v,mz,ez⟩
  rw [eq] at c
  unfold balance; omega

theorem balance_direct (d : Rates rate) (u : NoncoverUnit (real L) M E z)
    (nz : z ∉ marks) : rate E z ≤ balance L marks rate M E z := by
  have a : 0 ≤ shareCell (real L) M E z := by unfold shareCell; split <;> omega
  have b : directCell (real L) marks rate M E z = rate E z := ite_eq_left ⟨nz,u⟩
  have c : 0 ≤ mass L (fun H => backCell (real L) marks rate M E H z) :=
    mass_nn (fun _ _ => Back_nn d)
  unfold balance; omega

theorem wallet_min (d : Rates rate) {t : Int}
    (all : ∀ z ∈ pick S D, t ≤ balance L marks rate M E z) :
    t * (pick S D).length ≤ wallet L S marks rate M E := by
  change t * (select S D).length ≤ _
  rw [← tally]
  apply mass_le
  intro z hz
  split
  · next dz => exact all z (picked.mpr ⟨hz,dz⟩)
  · exact balance_nn d

theorem wallet_shared (d : Rates rate) (cv : Cover (real L) E M) :
    ((pick S (Shared (real L) M E)).length : Int) ≤ wallet L S marks rate M E := by
  have h := wallet_min (S := S) (marks := marks) (D := Shared (real L) M E)
    d (fun _ hz => balance_share d cv (picked.mp hz).2)
  rw [Int.one_mul] at h
  exact h

#check wallet_bound
#print axioms balance_bound
#print axioms Marked.mass
#print axioms wallet_bound
#print axioms balance_back
#print axioms balance_direct
#print axioms wallet_shared
end
end H7Three
