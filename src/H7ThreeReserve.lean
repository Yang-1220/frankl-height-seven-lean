import H7ThreeCrossing

/-! The simultaneous private-repair dichotomy, independent of
other senders' choices. A reserve row is exclusive to one cover and
is incompatible with every recovery from the same source. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}


def Stash (F : Region α → Prop) (M E H : Region α) : Prop :=
  Recovery F M E H ∨ Reserve F M E H

def Backed (F : Region α → Prop) (M E : Region α) : Prop := ∃ H, Stash F M E H

theorem Stash.unique (v : Stash F M E H) (u : Stash F M B H) : E = B := by
  rcases v with v | v <;> rcases u with u | u
  · exact v.unique u
  · exact False.elim (v.not_containing u.coreInside)
  · exact False.elim (u.not_containing v.coreInside)
  · exact v.unique u

theorem Stash.cover (v : Stash F M E H) : Cover F E M :=
  v.elim (fun a => a.upper) (fun a => a.parent)

theorem Stash.units (v : Stash F M E H) (s : System F) (mz : M z) (nz : ¬ E z) :
    NoncoverUnit F M H z := by
  rcases v with u | u
  · exact u.pays s.good s.cap mz nz
  · exact (unique_cover_pays s.good s.cap u.parent u.closed u.below u.only
      u.coreInside mz nz).1

theorem Special.two_shared (u : Special F S g E x) (s : System F)
    (p : Selection F S) (lines : ChoiceLines F S g) (cv : Cover F E M)
    (keep : Incl (core F M) (core F E)) (land : specialDest F g E x = M) :
    2 ≤ (pick S (Shared F M E)).length := by
  obtain ⟨a,b,ha,hb,ab,sa,sb⟩ := u.shared s p lines cv keep land
  have sub : [a,b] ⊆ pick S (Shared F M E) := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact picked.mpr ⟨(picked.mp ha).1,sa⟩
    · exact picked.mpr ⟨(picked.mp hb).1,sb⟩
  exact (show [a,b].Nodup by simp [ab]).length_le_of_subset sub

theorem LinePlan.send_bound (q : LinePlan F S g E a b c marks sends)
    (nd : T.Nodup) (sub : T ⊆ sends) : T.length ≤ 3 := by
  have i : T ⊆ [a,b,c] := fun t ht => (q.send t (sub ht)).1
  exact nd.length_le_of_subset i

theorem LinePlan.shared_supply (q : LinePlan F S g E a b c marks sends) (s : System F)
    (p : Selection F S) (lines : ChoiceLines F S g) (cv : Cover F E M)
    (keep : Incl (core F M) (core F E)) (no : ¬ FreeRow F M E)
    (nd : T.Nodup) (sub : T ⊆ sends) (land : ∀ x ∈ T, specialDest F g E x = M) :
    2 * T.length ≤ (pick S (Shared F M E)).length := by
  have size := q.send_bound nd sub
  have all (x : α) (hx : x ∈ T) :=
    q.offerPair s p lines cv keep no sub hx (land x hx)
  cases T with
  | nil => simp
  | cons x T =>
    obtain ⟨B,U,u⟩ := all x (by simp)
    cases T with
    | nil =>
      exact u.source.two_shared s p lines cv keep u.land
    | cons y T =>
      obtain ⟨A,V,v⟩ := all y (by simp)
      have xy : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      cases T with
      | nil => exact u.four v s p lines (by simp) (by simp) xy
      | cons z T =>
        obtain ⟨D,W,w'⟩ := all z (by simp)
        have xz : x ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have yz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
        have six := u.six v w' s p lines (by simp) (by simp) (by simp) xy xz yz
        simp only [List.length_cons] at size ⊢
        omega

/-- A special block of a rank-five line-core cover, restricted to any
single target M. Either the cover has 2d different shared incidences or
it has 2d increments with a common exclusive noncover row. -/
theorem LinePlan.retained_supply (q : LinePlan F S g E a b c marks sends) (s : System F)
    (p : Selection F S) (lines : ChoiceLines F S g) (cv : Cover F E M)
    (keep : Incl (core F M) (core F E))
    (nd : T.Nodup) (sub : T ⊆ sends) (land : ∀ x ∈ T, specialDest F g E x = M) :
    2 * T.length ≤ (pick S (Shared F M E)).length ∨
    (2 * T.length ≤ (gap S M E).length ∧
      ∃ H, Reserve F M E H ∧ ∀ z ∈ gap S M E,
        NoncoverUnit F M H z ∧ ∀ B, ¬ Recovery F M B H) := by
  by_cases h : FreeRow F M E
  · obtain ⟨H,v⟩ := h
    exact Or.inr ⟨(special_capacity s p lines nd (q.send_bound nd sub)
      (fun x hx => ⟨q.special (sub hx),land x hx⟩)).1,H,v,fun _ hz => v.units s hz⟩
  · exact Or.inl (q.shared_supply s p lines cv keep h nd sub land)

/-- A block is either from a single low special, or from the chosen
generating triple of a line-core sender. Both clauses are local to E;
the list T consists of distinct instructions directed to M. -/
structure Block (F : Region α → Prop) (S : List α) (g : α → Region α)
    (M E : Region α) (T : List α) : Prop where
  nd : T.Nodup
  source : ∀ x ∈ T, Special F S g E x
  land : ∀ x ∈ T, specialDest F g E x = M
  kind : T.length ≤ 1 ∨ ∃ a b c marks sends, LinePlan F S g E a b c marks sends ∧ T ⊆ sends

theorem Block.size (q : Block F S g M E T) : T.length ≤ 3 := by
  rcases q.kind with h | ⟨_,_,_,_,_,plan,sub⟩
  · omega
  · exact plan.send_bound q.nd sub

theorem Block.gaps (q : Block F S g M E T) (s : System F) (p : Selection F S)
    (lines : ChoiceLines F S g) :
    2 * T.length ≤ (gap S M E).length ∧ (T ≠ [] → T.length + 2 ≤ (gap S M E).length) :=
  special_capacity s p lines q.nd q.size (fun x hx => ⟨q.source x hx,q.land x hx⟩)

theorem Block.supply (q : Block F S g M E T) (s : System F) (p : Selection F S)
    (lines : ChoiceLines F S g) (cv : Cover F E M) :
    2 * T.length ≤ (pick S (Shared F M E)).length ∨
    (Backed F M E ∧ 2 * T.length ≤ (gap S M E).length) := by
  by_cases keep : Incl (core F M) (core F E)
  · rcases q.kind with h | ⟨_,_,_,_,_,plan,sub⟩
    · by_cases pos : 0 < T.length
      · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
        have := (q.source x hx).two_shared s p lines cv keep (q.land x hx)
        exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · rcases plan.retained_supply s p lines cv keep q.nd sub q.land with e | ⟨e,H,v,_⟩
      · exact Or.inl e
      · exact Or.inr ⟨⟨H,Or.inr v⟩,e⟩
  · obtain ⟨H,_,v⟩ := recovery_exists s.good cv keep
    exact Or.inr ⟨⟨H,Or.inl v⟩,(q.gaps s p lines).1⟩

#check LinePlan.retained_supply
#check Block.supply
#print axioms Stash.unique
#print axioms Stash.units
#print axioms LinePlan.retained_supply
#print axioms Block.supply
end
end H7Three
