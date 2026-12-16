import H7ThreeWallet

/-! Canonical marked columns and the two-mark price rule.
The same rate function gives the full direct ticket precisely at
eligible two-mark collisions, and leaves protected rows whole. -/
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


structure Control (F : Region α → Prop) (S : List α) (M : Region α)
    (marks : List α) : Prop where
  ok : Marked F S M marks
  thin : ∀ D, Line F D → (pick marks D).length ≤ 2
  alone : ∀ x ∈ marks, ∃ E, Cover F E M ∧ ¬ E x ∧ ∀ y ∈ marks, y ≠ x → E y

theorem no_marks : Control F S M [] :=
  ⟨⟨by simp,by simp⟩,by simp [pick],by simp⟩

theorem one_mark (v : Recovery F M E H) (u : Mark F S M H z) (nz : ¬ E z) :
    Control F S M [z] := by
  refine ⟨⟨by simp,by simpa using (show ∃ H, Mark F S M H z from ⟨H,u⟩)⟩,?_,?_⟩
  · intro D _
    have := List.length_filter_le (fun x => decide (D x)) [z]
    unfold pick; simp at this; omega
  · intro x hx
    have e : x = z := by simpa using hx
    subst x
    exact ⟨E,v.upper,nz,by simp⟩

theorem LinePlan.control (q : LinePlan F S g M a b c marks sends) :
    Control F S M marks := by
  refine ⟨⟨q.markND,?_⟩,fun _ l => q.thin l,?_⟩
  · intro x hx
    obtain ⟨_,H,_,m,_,_⟩ := q.available hx
    exact ⟨H,m⟩
  · intro x hx
    obtain ⟨E,_,v,_,nx,others⟩ := q.available hx
    exact ⟨E,v.upper,nx,others⟩

theorem Control.sub (m : Control F S M marks) : marks ⊆ S := by
  intro z hz
  obtain ⟨_,u⟩ := m.ok.2 _ hz
  exact u.1

theorem Control.share (m : Control F S M marks) (hx : x ∈ gap marks M E)
    (hy : y ∈ gap marks M E) (ne : x ≠ y) : x ∈ pick S (Shared F M E) := by
  obtain ⟨xp,mx,nx⟩ := gapped.mp hx
  obtain ⟨yp,_,ny⟩ := gapped.mp hy
  obtain ⟨B,cb,bx,rest⟩ := m.alone _ xp
  have diff : B ≠ E := fun e => ny (e ▸ rest _ yp (Ne.symm ne))
  exact picked.mpr ⟨m.sub xp,mx,nx,B,cb,diff,bx⟩

theorem Control.double (m : Control (real L) S M marks) (d : Rates rate)
    (cv : Cover (real L) E M) (large : 2 ≤ (gap marks M E).length) :
    2 ≤ wallet L S marks rate M E := by
  have nd : (gap marks M E).Nodup := m.ok.1.sublist List.filter_sublist
  obtain ⟨x,y,hx,hy,xy⟩ := two_in nd large
  have sub : [x,y] ⊆ pick S (Shared (real L) M E) := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact m.share hx hy xy
    · exact m.share hy hx (Ne.symm xy)
  have h : 2 ≤ (pick S (Shared (real L) M E)).length :=
    (show [x,y].Nodup by simp [xy]).length_le_of_subset sub
  have b := wallet_shared (marks := marks) (S := S) d cv
  omega

def Heavy (F : Region α → Prop) (S : List α) (g : α → Region α)
    (marks : List α) (H : Region α) (z : α) :=
  ∃ x, Special F S g H x ∧ z ∈ pick S (g x) ∧ 2 ≤ (pick marks (g x)).length

def price (F : Region α → Prop) (S : List α) (g : α → Region α)
    (marks : List α) (H : Region α) (z : α) : Int :=
  if LowUnmarked F S H then if Heavy F S g marks H z then 2 else 1 else 0

theorem price_valid : Rates (price F S g marks) := by
  intro H z
  unfold price
  split <;> first | omega | (split <;> omega)

theorem Stash.below (v : Stash F M E H) : Proper H E :=
  v.elim (fun r => r.below) (fun r => r.below)

theorem Stash.not_heavy (v : Stash F M E H) (s : System F)
    (lines : ChoiceLines F S g) (m : Control F S M marks)
    (small : (gap marks M E).length < 2) (mz : M z) (nz : ¬ E z) :
    ¬ Heavy F S g marks H z := by
  rintro ⟨x,u,hz,large⟩
  obtain ⟨line,dx,_⟩ := lines x u.unselected
  have ex := v.below.1 _ u.label
  have mx := v.cover.lt.1 _ ex
  have xz : x ≠ z := fun e => nz (e ▸ ex)
  have gm := line.force s v.cover.high dx (picked.mp hz).2 xz mx mz
  have nd : (pick marks (g x)).Nodup := m.ok.1.sublist List.filter_sublist
  have sub : pick marks (g x) ⊆ gap marks M E := by
    intro t ht
    obtain ⟨tm,dt⟩ := picked.mp ht
    have xt : x ≠ t := fun e => u.unselected (e.symm ▸ m.sub tm)
    exact gapped.mpr ⟨tm,gm _ dt,fun et =>
      nz (line.force s v.cover.low dx dt xt ex et z (picked.mp hz).2)⟩
  have := nd.length_le_of_subset sub
  omega

theorem Stash.half (v : Stash (real L) M E H) (s : System (real L))
    (nd : L.Nodup) (lines : ChoiceLines (real L) S g) (m : Control (real L) S M marks)
    (small : (gap marks M E).length < 2) (mz : M z) (nz : ¬ E z) (nm : z ∉ marks) :
    1 ≤ balance L marks (price (real L) S g marks) M E z := by
  have b := balance_back (rate := price (real L) S g marks) price_valid nd v nm mz nz
  have n := v.not_heavy s lines m small mz nz
  unfold price at b ⊢
  simp only [n,ite_false] at b
  split at b <;> omega

theorem Stash.whole (v : Stash (real L) M E H) (nd : L.Nodup)
    (safe : ¬ LowUnmarked (real L) S H) (mz : M z) (nz : ¬ E z) (nm : z ∉ marks) :
    2 ≤ balance L marks (price (real L) S g marks) M E z := by
  have b := balance_back (rate := price (real L) S g marks) price_valid nd v nm mz nz
  have n : price (real L) S g marks H z = 0 := ite_eq_right safe
  rw [n] at b
  omega

#check Control.double
#check Stash.half
#print axioms LinePlan.control
#print axioms Control.double
#print axioms Stash.not_heavy
#print axioms Stash.half
#print axioms Stash.whole
end
end H7Three
