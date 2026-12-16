import H7DeepSlice

/-! Derive the star and uniqueness assumptions from deletion collisions.
No pair-cap-three lemma and no use of star-dependent counting here. -/
namespace H7Forced
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7DeepSlice H7ResidualGreedy Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {x y z : α} {D E : Region α}

def Collision (F : Region α → Prop) :=
  ∀ x, ∃ D E, F D ∧ F E ∧ D x ∧ ¬ E x ∧ ∀ y, y ≠ x → (D y ↔ E y)

theorem asymmetric (c : Collision F) (yx : y ≠ x)
    (h : sing F x y) : ¬ sing F y x := by
  obtain ⟨D,E,fd,fe,dx,ex,agree⟩ := c x
  have ey := (agree y yx).mp (force fd dx _ h)
  exact fun t => ex (force fe ey _ t)

theorem strict_force (f : Family F L) (c : Collision F) (yx : y ≠ x)
    (h : sing F x y) : Proper (sing F y) (sing F x) :=
  ⟨force (f.singles _) h,fun eq => asymmetric c yx h (eq.symm ▸ single_self F x)⟩

theorem depth_one (f : Family F L) (bot : F zero) (x : α) :
    Depth F (sing F x) 1 :=
  Depth.next (Depth.base bot) (f.singles _)
    ⟨fun _ h => False.elim h,fun eq => (show zero x from eq.symm ▸ single_self F x)⟩

theorem stars (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (proper : ProperRows F) (c : Collision F) : Stars F := by
  intro x y h ne z t
  apply Classical.byContradiction
  intro out
  have d2 := Depth.next (depth_one f bot _) (f.singles _) (strict_force f c ne h)
  exact shallow f bot cap proper z
    (Depth.next d2 (f.singles _) (strict_force f c out t))

theorem unique_predecessor (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (proper : ProperRows F) (c : Collision F) : Unique F := by
  intro x y z ny nz hy hz
  obtain ⟨D,E,fd,fe,dx,ex,agree⟩ := c x
  let K := proj (sing F x) E
  have fk : F K := f.meets _ _ (f.singles _) fe
  have top : Proper K (sing F x) :=
    ⟨fun _ h => h.1,fun eq => ex (show K x from eq.symm ▸ single_self F x).2⟩
  have low (v : α) (ne : v ≠ x) (hv : sing F x v) : sing F v = K := by
    have kv : K v := ⟨hv,(agree _ ne).mp (force fd dx _ hv)⟩
    apply Classical.byContradiction
    intro diff
    have d2 := Depth.next (depth_one f bot v) fk ⟨force fk kv,diff⟩
    exact shallow f bot cap proper x (Depth.next d2 (f.singles _) top)
  have eq := (low y ny hy).trans (low z nz hz).symm
  exact Classical.byContradiction (fun diff =>
    (strict_force f c diff (eq ▸ single_self F y)).2 eq)

#print axioms stars
#print axioms unique_predecessor
end
end H7Forced
