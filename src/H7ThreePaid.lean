import H7ThreePricing

/-! Actual half-unit lower bounds for every special block, including the
two-mark rule, a protected recovery, and the simultaneous reserve case. -/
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


def bank (L : List (Region α)) (S : List α) (g : α → Region α)
    (marks : List α) (M E : Region α) :=
  wallet L S marks (price (real L) S g marks) M E

theorem bank_nn : 0 ≤ bank L S g marks M E := wallet_nn price_valid

theorem bank_bound (s : System (real L)) (nd : L.Nodup)
    (m : Control (real L) S M marks) (p : Selection (real L) S) :
    2 * (marks.length : Int) + mass L (bank L S g marks M) ≤
      2 * (residual L S M + (pick S (core (real L) M)).length) :=
  wallet_bound s nd price_valid m.ok p

theorem unmarked_count (p : Selection F S) (D : Region α) (marks : List α) :
    (pick S D).length ≤ (pick marks D).length +
      (pick S (fun z => D z ∧ z ∉ marks)).length := by
  have nd : (pick S D).Nodup := p.nd.sublist List.filter_sublist
  have sub : pick S D ⊆ pick marks D ++ pick S (fun z => D z ∧ z ∉ marks) := by
    intro z hz
    obtain ⟨zs,dz⟩ := picked.mp hz
    apply List.mem_append.mpr
    by_cases h : z ∈ marks
    · exact Or.inl (picked.mpr ⟨h,dz⟩)
    · exact Or.inr (picked.mpr ⟨zs,dz,h⟩)
  simpa using nd.length_le_of_subset sub

theorem Special.direct (u : Special (real L) S g E x) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (m : Control (real L) S M marks) (land : specialDest (real L) g E x = M)
    (nc : ¬ Cover (real L) E M) (low : LowUnmarked (real L) S E) :
    2 ≤ bank L S g marks M E := by
  let D := fun z => g x z ∧ z ∉ marks
  have h := unmarked_count p (g x) marks
  have t := lines x u.unselected
  have three : 3 ≤ (pick marks (g x)).length + (pick S D).length := t.2.2 ▸ h
  have thin := m.thin _ t.1
  have use (z : α) (hz : z ∈ pick S D) :
      price (real L) S g marks E z ≤ balance L marks (price (real L) S g marks) M E z := by
    obtain ⟨zs,dz,nz⟩ := picked.mp hz
    obtain ⟨ez,eq⟩ := u.arrives s lines (picked.mpr ⟨zs,dz⟩)
    exact balance_direct price_valid ⟨u.closed,ez,eq.trans land,nc⟩ nz
  by_cases large : 2 ≤ (pick marks (g x)).length
  · have b (z : α) (hz : z ∈ pick S D) :
        2 ≤ balance L marks (price (real L) S g marks) M E z := by
      have rate : price (real L) S g marks E z = 2 := by
        have heavy : Heavy (real L) S g marks E z :=
          ⟨x,u,picked.mpr ⟨(picked.mp hz).1,(picked.mp hz).2.1⟩,large⟩
        simp [price,low,heavy]
      have := use z hz
      omega
    have a := wallet_min price_valid b
    unfold bank
    omega
  · have b (z : α) (hz : z ∈ pick S D) :
        1 ≤ balance L marks (price (real L) S g marks) M E z := by
      have rate : 1 ≤ price (real L) S g marks E z := by
        unfold price
        rw [ite_eq_left low]
        split <;> omega
      exact Int.le_trans rate (use z hz)
    have a := wallet_min price_valid b
    unfold bank
    omega

theorem Stash.bank_half (v : Stash (real L) M E H) (s : System (real L))
    (nd : L.Nodup) (lines : ChoiceLines (real L) S g) (m : Control (real L) S M marks)
    (small : (gap marks M E).length < 2) :
    ((pick S (fun z => (M z ∧ ¬ E z) ∧ z ∉ marks)).length : Int) ≤ bank L S g marks M E := by
  have h := wallet_min (D := fun z => (M z ∧ ¬ E z) ∧ z ∉ marks) (S := S)
    price_valid (fun _ hz => v.half s nd lines m small (picked.mp hz).2.1.1
      (picked.mp hz).2.1.2 (picked.mp hz).2.2)
  rw [Int.one_mul] at h
  exact h

theorem Stash.bank_plain (v : Stash (real L) M E H) (s : System (real L))
    (nd : L.Nodup) (lines : ChoiceLines (real L) S g) :
    ((gap S M E).length : Int) ≤ bank L S g [] M E := by
  have h := wallet_min (D := fun z => M z ∧ ¬ E z) (S := S) price_valid
    (fun z hz => v.half s nd lines no_marks (by simp [gap,pick])
      (picked.mp hz).2.1 (picked.mp hz).2.2 (by simp))
  rw [Int.one_mul] at h
  exact h

theorem Stash.bank_protected (v : Stash (real L) M E H) (nd : L.Nodup)
    (safe : ¬ LowUnmarked (real L) S H) :
    2 * ((gap S M E).length : Int) ≤ bank L S g [] M E :=
  wallet_min (D := fun z => M z ∧ ¬ E z) (S := S) price_valid
    (fun _ hz => v.whole nd safe (picked.mp hz).2.1 (picked.mp hz).2.2 (by simp))

theorem Block.at_cover (q : Block (real L) S g M E T)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (cv : Cover (real L) E M)
    (m : Control (real L) S M marks) (few : marks = [] ∨ T.length ≤ 1) :
    2 * (T.length : Int) ≤ bank L S g marks M E := by
  rcases q.supply s p lines cv with sh | ⟨⟨H,v⟩,len⟩
  · have := wallet_shared (S := S) (marks := marks)
      (rate := price (real L) S g marks) price_valid cv
    unfold bank
    omega
  rcases few with eq | few
  · subst marks
    have := v.bank_plain s nd lines
    omega
  by_cases none : T = []
  · subst T
    simpa using (bank_nn (L := L) (S := S) (g := g) (marks := marks) (M := M) (E := E))
  by_cases many : 2 ≤ (gap marks M E).length
  · have h : 2 ≤ bank L S g marks M E := m.double price_valid cv many
    omega
  have h := v.bank_half s nd lines m (by omega)
  have a := (q.gaps s p lines).2 none
  have b := unmarked_count p (fun z => M z ∧ ¬ E z) marks
  unfold gap at len a many
  omega

/-- All special claims at an actual target fit simultaneously, provided
the blocks are the chosen single low claims or the chosen rank-five
directions. Noncover arrivals must come from one low claim. -/
theorem Block.paid (q : Block (real L) S g M E T)
    (s : System (real L)) (nd : L.Nodup) (p : Selection (real L) S)
    (lines : ChoiceLines (real L) S g) (m : Control (real L) S M marks)
    (few : marks = [] ∨ T.length ≤ 1)
    (direct : T ≠ [] → ¬ Cover (real L) E M → T.length ≤ 1 ∧ LowUnmarked (real L) S E) :
    2 * (T.length : Int) ≤ bank L S g marks M E := by
  by_cases cv : Cover (real L) E M
  · exact q.at_cover s nd p lines cv m few
  by_cases none : T = []
  · subst T
    simpa using (bank_nn (L := L) (S := S) (g := g) (marks := marks) (M := M) (E := E))
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr none)
  obtain ⟨n,u⟩ := direct none cv
  have := (q.source x hx).direct s p lines m (q.land x hx) cv u
  omega

#check Block.paid
#check bank_bound
#print axioms bank_bound
#print axioms Special.direct
#print axioms Stash.bank_protected
#print axioms Block.at_cover
#print axioms Block.paid
end
end H7Three
