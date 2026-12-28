import H7ThreeMulti

/-! Low-rank singleton-core bills. A rank-four all-retained lower
interval produces the exact forbidden triangle; that triangle exclusion
itself remains a separate obligation. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}


def TriangleAt (F : Region α → Prop) (M : Region α) :=
  Depth F M 4 ∧ (∀ n, Depth F M n → n ≤ 4) ∧
  ∃ a b c, [a,b,c].Nodup ∧ cl F (labels [a,b,c]) = M ∧
    Depth F (pair F a b) 3 ∧ Depth F (pair F b c) 3 ∧ Depth F (pair F c a) 3

theorem point_core_depth (s : System F) (fm : F M) (k : core F M x) :
    Depth F (core F M) 1 :=
  Depth.next (Depth.base s.bottom) (core_closed s.good fm)
    ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ k)⟩

theorem low_core_unique (s : System F) (fm : F M)
    (high : ∀ n, Depth F M n → n ≤ 4) (kx : core F M x) (ky : core F M y) : x = y := by
  apply Classical.byContradiction; intro ne
  have d := two_depth s (core_closed s.good fm) kx ky ne
  have := high _ (core_line_depth s fm d)
  omega

theorem low_debt (s : System F) (fm : F M) (high : ∀ n, Depth F M n → n ≤ 4)
    (p : Selection F S) (kx : core F M x) (xs : x ∈ S) :
    (pick S (core F M)).length = 1 := by
  have n : (pick S (core F M)).Nodup := p.nd.sublist List.filter_sublist
  have pos := List.length_pos_iff_exists_mem.mpr (show ∃ y, y ∈ pick S (core F M)
    from ⟨x,picked.mpr ⟨xs,kx⟩⟩)
  apply Nat.le_antisymm _ pos
  have sub : pick S (core F M) ⊆ [x] := by
    intro y h
    exact List.mem_singleton.mpr (low_core_unique s fm high (picked.mp h).2 kx)
  simpa using n.length_le_of_subset sub

theorem low_rotate (s : System F) (fm : F M)
    (e : grow F (core F M) [a,b,c] = M) : grow F (core F M) [b,c,a] = M := by
  have eq : withLabels (core F M) [b,c,a] = withLabels (core F M) [a,b,c] := by
    funext z
    simp [withLabels,or_assoc,or_left_comm,or_comm]
  have i : Incl (withLabels (core F M) [a,b,c]) M :=
    (grow_le_iff F fm _ _).mp (by rw [e]; exact incl_refl M)
  rw [grow_eq_cl F s.good (core_closed s.good fm) fm _ (eq.symm ▸ i),eq,
    ← grow_eq_cl F s.good (core_closed s.good fm) fm _ i,e]

theorem retained_pair (s : System F) (fm : F M) (high : ∀ n, Depth F M n → n ≤ 4)
    (d4 : Depth F M 4) (k : core F M x)
    (all : ∀ E, Cover F E M → Incl (core F M) (core F E))
    (e : grow F (core F M) [a,b,c] = M) : Depth F (pair F a b) 3 := by
  let H := face F M a b
  have mn := core_min s d4 e rfl
  have hm : Proper H M := by
    have h : Proper H (step F H c) := prefix_strict F [a,b] c [] mn
    have he : step F H c = M := e
    rw [he] at h
    exact h
  have fh : F H := grow_closed F s.good (core_closed s.good fm) fm [a,b] hm.1
  have d := point_core_depth s fm k
  have ab : Minimum F (core F M) H [a,b] := by
    refine ⟨rfl,?_⟩
    intro Y gen
    have fin : grow F (core F M) (Y ++ [c]) = M := by
      rw [grow_append,gen]
      exact e
    have := mn.2 _ fin
    simp at this
    simp; omega
  have dep : Depth F H 3 := depth_of_minimum F s.good d fh ab
  have cv : Cover F H M := by
    refine ⟨fh,fm,hm,?_⟩
    intro B fb f g
    have := high _ (Depth.next (Depth.next dep fb f) fm g)
    omega
  have eq : pair F a b = H := restore s.good s.cap fh (all H cv) ab.1
  exact eq.symm ▸ dep

/-- Exhaustive local obstruction: a core point and retention at every
cover imply a *rank-four* three-edge triangle. -/
theorem retained_triangle (s : System F) (fm : F M) (high : ∀ n, Depth F M n → n ≤ 4)
    (k : core F M x) (all : ∀ E, Cover F E M → Incl (core F M) (core F E)) :
    TriangleAt F M := by
  have zm : Proper zero M := ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ k.1)⟩
  obtain ⟨B,b,_⟩ := cofinal s.cap fm s.bottom zm
  have d4 := Depth.next (core_point_depth s b.low (all B b x k)) fm b.lt
  have d := point_core_depth s fm k
  obtain ⟨X,gen,dep⟩ := extend s.good s.cap fm d (core_le F M)
  have full := restore s.good s.cap fm (incl_refl _) gen
  have lower := three_needed s d4 full
  have hi := high _ dep
  have eq : X.length = 3 := by omega
  obtain ⟨a,u,c,l⟩ : ∃ a u c, X = [a,u,c] := by
    cases X with
    | nil => simp at eq
    | cons a Y =>
      cases Y with
      | nil => simp at eq
      | cons u Z =>
        cases Z with
        | nil => simp at eq
        | cons c V =>
          have : V = [] := by simpa using eq
          exact ⟨a,u,c,by rw [this]⟩
  subst X
  have rot := low_rotate s fm gen
  exact ⟨d4,high,a,u,c,minimum_nodup F s.good fm (core_min s d4 gen rfl),full,
    retained_pair s fm high d4 k all gen,retained_pair s fm high d4 k all rot,
    retained_pair s fm high d4 k all (low_rotate s fm rot)⟩

def CanMark (F : Region α → Prop) (S : List α) (M : Region α) :=
  ∃ E H z, Recovery F M E H ∧ Mark F S M H z ∧ ¬ E z

/-- At a low target a mark takes priority over every special. If there
is no mark and no forbidden triangle, then the sender either has rank
four or contains exactly one selected point. -/
theorem low_plan (s : System F) (fm : F M) (high : ∀ n, Depth F M n → n ≤ 4)
    (p : Selection F S) (lines : ChoiceLines F S g) (none : ¬ TriangleAt F M)
    (positive : 0 < (pick S (core F M)).length) :
    (pick S (core F M)).length = 1 ∧
    (CanMark F S M ∨ (¬ CanMark F S M ∧ (∃ y, Special F S g M y) ∧
      (Depth F M 4 ∨ (pick S M).length = 1))) := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp positive
  obtain ⟨xs,k⟩ := picked.mp hx
  refine ⟨low_debt s fm high p k xs,?_⟩
  by_cases can : CanMark F S M
  · exact Or.inl can
  have someCover : ∃ E, Cover F E M ∧ Nonretained F E M := by
    apply Classical.byContradiction
    intro bad
    exact none (retained_triangle s fm high k
      (fun E c => Classical.byContradiction (fun n => bad ⟨E,c,n⟩)))
  obtain ⟨E,c,n⟩ := someCover
  have send : ∃ y, Special F S g M y := by
    rcases mark_or_special s p lines c n with ⟨H,z,v,t,nz⟩ | ⟨y,u,_⟩
    · exact False.elim (can ⟨E,H,z,v,t,nz⟩)
    · exact ⟨y,u⟩
  refine Or.inr ⟨can,send,?_⟩
  by_cases d : Depth F M 4
  · exact Or.inl d
  right
  have hi : ∀ n, Depth F M n → n ≤ 3 := by
    intro n dn
    apply Classical.byContradiction; intro bad
    exact d (shorten dn (by omega))
  have nd : (pick S M).Nodup := p.nd.sublist List.filter_sublist
  have sub : pick S M ⊆ [x] := by
    intro y hy
    obtain ⟨ys,my⟩ := picked.mp hy
    by_cases eq : x = y
    · simp [eq]
    have ky : ¬ core F M y := fun h => eq (low_core_unique s fm high k h)
    obtain ⟨B,b,nb⟩ := cover_without my ky
    obtain ⟨H,_,v⟩ := recovery_exists s.good b (low_nonretained s fm hi k b)
    exact False.elim (can ⟨B,H,y,v,⟨ys,v.pays s.good s.cap my nb⟩,nb⟩)
  have bound := nd.length_le_of_subset sub
  have pos := List.length_pos_iff_exists_mem.mpr
    (show ∃ y, y ∈ pick S M from ⟨x,picked.mpr ⟨xs,k.1⟩⟩)
  simp at bound
  omega

#check retained_triangle
#check low_plan
#print axioms low_debt
#print axioms retained_pair
#print axioms retained_triangle
#print axioms low_plan
end
end H7Three
