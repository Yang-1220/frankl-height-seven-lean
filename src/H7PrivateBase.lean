import H7PrivateStrict
import H7ThreeBook

/-! In a full selection a first nonempty low core forces strictness.
Hence the absence of low slack also rules out all base sheets. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo H7Line Classical
noncomputable section
universe u
variable {α : Type u} {L : List (Region α)} {M : Region α} {S : List α} {x : α}
variable {g : α → Region α} {f : Region α → Sheet α}

theorem two_free_at (p : Selection (real L) S)
    {z y : α} (sz : z ∈ S) (sy : y ∈ S) (zy : z ≠ y) (mz : M z) (my : M y)
    (fz : 1 ≤ free L M z) (fy : 1 ≤ free L M y) :
    2 ≤ mass (pick S M) (free L M) := by
  have nd : (pick S M).Nodup := p.nd.sublist List.filter_sublist
  have iz := picked.mpr ⟨sz,mz⟩
  have iy := picked.mpr ⟨sy,my⟩
  have le :
      mass (pick S M) (fun a => (if a = z then (1 : Int) else 0) +
        (if a = y then 1 else 0)) ≤ mass (pick S M) (free L M) := by
    apply mass_le
    intro a _
    by_cases e : a = z
    · subst a
      simpa [zy] using fz
    by_cases h : a = y
    · subst a
      simpa [e] using fy
    simp only [ite_eq_right e,ite_eq_right h]
    unfold free
    omega
  rw [mass_add,spike nd z 1,spike nd y 1,ite_eq_left iz,ite_eq_left iy] at le
  exact le

theorem pure_low_strict (s : System (real L)) (fm : real L M)
    (p : Selection (real L) S) (all : ∀ x, x ∈ S) (_nd : L.Nodup)
    (k : core (real L) M x)
    (prior : ∀ E, real L E → Proper E M → ∀ z, ¬ core (real L) E z)
    (hi : ∀ n, Depth (real L) M n → n ≤ 4) : 0 < residual L S M := by
  obtain ⟨z,sz,y,sy,zy,E,B,H,D,u,v,mz,ez,my,by'⟩ :=
    pure_strict s fm all k prior
  have fz := (u.pays s.good s.cap mz ez).available
  have fy := (v.pays s.good s.cap my by').available
  have cash := two_free_at p sz sy zy mz my fz fy
  have more : 0 ≤ mass (pick S M) (extra L M) := by
    apply mass_nn
    intro w _
    unfold extra
    omega
  have debt := low_debt s fm hi p k (all x)
  unfold residual
  omega

theorem pure_no_low_core (s : System (real L)) (p : Selection (real L) S)
    (all : ∀ x, x ∈ S) (nd : L.Nodup)
    (lo : ∀ M ∈ L, (∀ n, Depth (real L) M n → n ≤ 4) → residual L S M ≤ 0)
    (t : Nat) (le : t ≤ 4) (fm : real L M)
    (hi : ∀ n, Depth (real L) M n → n ≤ t) : ∀ z, ¬ core (real L) M z := by
  induction t using Nat.strongRecOn generalizing M with
  | ind t ih =>
    intro z kz
    have prior : ∀ E, real L E → Proper E M → ∀ y, ¬ core (real L) E y := by
      intro E fe em
      have pos := hi _ (Depth.next (Depth.base fe) fm em)
      refine ih (t-1) (by omega) (by omega) fe ?_
      intro n d
      have := hi _ (Depth.next d fm em)
      omega
    have bound := fun n (d : Depth (real L) M n) => Nat.le_trans (hi n d) le
    exact Int.not_lt_of_ge (lo M fm bound) (pure_low_strict s fm p all nd kz prior bound)

theorem pure_no_base (s : System (real L)) (p : Selection (real L) S)
    (all : ∀ x, x ∈ S) (nd : L.Nodup) (q : Book (real L) S g f)
    (lo : ∀ M ∈ L, (∀ n, Depth (real L) M n → n ≤ 4) → residual L S M ≤ 0) :
    ∀ E ∈ L, (f E).base = 0 := by
  intro E fe
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨_,_,_,⟨x,_,k⟩,_,no⟩ := (q E fe).baseCase nonzero
  have not6 : ¬ Depth (real L) E 6 := fun d => nonzero ((q E fe).high d).2.2
  have bound := at_most (k:=5) not6
  have prior : ∀ B, real L B → Proper B E → ∀ z, ¬ core (real L) B z := by
    intro B fb be
    refine pure_no_low_core s p all nd lo 4 (Nat.le_refl _) fb ?_
    intro n d
    have := bound _ (Depth.next d fe be)
    omega
  obtain ⟨z,sz,_,_,_,B,_,H,_,u,_,mz,nz,_⟩ := pure_strict s fe all k prior
  exact no ⟨B,H,z,u,⟨sz,u.pays s.good s.cap mz nz⟩,nz⟩

end
end H7Three
#check H7Three.pure_low_strict
#check H7Three.pure_no_base
#print axioms H7Three.pure_low_strict
#print axioms H7Three.pure_no_base

