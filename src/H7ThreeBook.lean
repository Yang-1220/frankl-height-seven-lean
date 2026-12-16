import H7ThreePaid

/-! Construct one set of sender instructions for every actual row.
The only local geometry obstruction still required here is the
explicit rank-four triangle. The high rows never mark or send. -/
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


structure Sheet (α : Type u) where
  marks : List α
  sends : List α
  base : Nat

structure Correct (F : Region α → Prop) (S : List α) (g : α → Region α)
    (E : Region α) (u : Sheet α) : Prop where
  control : Control F S E u.marks
  distinct : u.sends.Nodup
  source : ∀ x ∈ u.sends, Special F S g E x
  high : Depth F E 6 → u.marks = [] ∧ u.sends = [] ∧ u.base = 0
  low : ¬ Depth F E 6 → u.marks.length + u.sends.length + u.base =
    (pick S (core F E)).length
  kind : u.sends ≠ [] →
    (u.sends.length = 1 ∧ LowUnmarked F S E) ∨
    (Depth F E 5 ∧ ∃ a b c, LinePlan F S g E a b c u.marks u.sends)
  baseCase : u.base ≠ 0 → u.base = 1 ∧ u.sends = [] ∧ Depth F E 5 ∧
    (∃ x ∈ S, core F E x) ∧ (¬ Depth F (core F E) 2) ∧ ¬ CanMark F S E

def Book (F : Region α → Prop) (S : List α) (g : α → Region α)
    (f : Region α → Sheet α) : Prop := ∀ E, F E → Correct F S g E (f E)

theorem at_most {k : Nat} (no : ¬ Depth F M (k+1)) :
    ∀ n, Depth F M n → n ≤ k := by
  intro n d
  apply Classical.byContradiction
  intro h
  exact no (shorten d (by omega))

theorem small_core (s : System F) (p : Selection F S) (fm : F M)
    (small : ¬ Depth F (core F M) 2) (positive : 0 < (pick S (core F M)).length) :
    (pick S (core F M)).length = 1 ∧ ∃ x ∈ S, core F M x := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp positive
  have n : (pick S (core F M)).Nodup := p.nd.sublist List.filter_sublist
  refine ⟨?_,x,picked.mp hx⟩
  apply Nat.le_antisymm _ positive
  have sub : pick S (core F M) ⊆ [x] := by
    intro y hy
    exact List.mem_singleton.mpr (Classical.byContradiction fun ne =>
      small (two_depth s (core_closed s.good fm) (picked.mp hy).2 (picked.mp hx).2 ne))
  exact n.length_le_of_subset sub

theorem sheet_exists (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (fm : F M) (no : ¬ TriangleAt F M) : ∃ u, Correct F S g M u := by
  by_cases hi : Depth F M 6
  · exact ⟨⟨[],[],0⟩,no_marks,by simp,by simp,by simp,by simp [hi],by simp,by simp⟩
  by_cases dk : Depth F (core F M) 2
  · obtain ⟨d,_,a,b,c,U,V,q⟩ := line_plan s fm (at_most hi) dk p lines
    exact ⟨⟨U,V,0⟩,q.control,q.sendND,fun _ h => q.special h,fun h => False.elim (hi h),
      fun _ => q.bill,fun _ => Or.inr ⟨d,a,b,c,q⟩,by simp⟩
  by_cases pos : 0 < (pick S (core F M)).length
  · obtain ⟨one,k⟩ := small_core s p fm dk pos
    by_cases mark : CanMark F S M
    · obtain ⟨E,H,z,v,u,nz⟩ := mark
      exact ⟨⟨[z],[],0⟩,one_mark v u nz,by simp,by simp,fun h => False.elim (hi h),
        fun _ => one.symm,by simp,by simp⟩
    by_cases d : Depth F M 5
    · exact ⟨⟨[],[],1⟩,no_marks,by simp,by simp,fun h => False.elim (hi h),
        fun _ => one.symm,by simp,fun _ => ⟨rfl,rfl,d,k,dk,mark⟩⟩
    have top4 := at_most d
    obtain ⟨_,⟨x,u⟩,_⟩ := (low_plan s fm top4 p lines no pos).2.resolve_left mark
    refine ⟨⟨[],[x],0⟩,no_marks,by simp,?_,fun h => False.elim (hi h),
      fun _ => one.symm,fun _ => Or.inl ⟨rfl,top4,k,mark⟩,by simp⟩
    intro y hy
    have e : y = x := by simpa using hy
    exact e.symm ▸ u
  · have eq : (pick S (core F M)).length = 0 := by omega
    exact ⟨⟨[],[],0⟩,no_marks,by simp,by simp,by simp,fun _ => eq.symm,by simp,by simp⟩

theorem book_exists (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (no : ∀ M, F M → ¬ TriangleAt F M) : ∃ f, Book F S g f := by
  have all (M : Region α) : ∃ u, F M → Correct F S g M u := by
    by_cases h : F M
    · obtain ⟨u,v⟩ := sheet_exists s p lines h (no M h)
      exact ⟨u,fun _ => v⟩
    · exact ⟨⟨[],[],0⟩,fun t => False.elim (h t)⟩
  exact ⟨fun M => Classical.choose (all M),fun M => Classical.choose_spec (all M)⟩

variable {u : Sheet α} {f : Region α → Sheet α}

def posted (F : Region α → Prop) (g : α → Region α)
    (E M : Region α) (u : Sheet α) : List α :=
  pick u.sends (fun x => specialDest F g E x = M)

theorem post_sub : posted F g E M u ⊆ u.sends := fun _ h => (picked.mp h).1

theorem Correct.post_block (q : Correct F S g E u) (M : Region α) :
    Block F S g M E (posted F g E M u) := by
  refine ⟨q.distinct.sublist List.filter_sublist,fun x h => q.source x (post_sub h),
    fun _ h => (picked.mp h).2,?_⟩
  have le : (posted F g E M u).length ≤ u.sends.length :=
    (show (posted F g E M u).Nodup from q.distinct.sublist List.filter_sublist).length_le_of_subset post_sub
  by_cases h : u.sends = []
  · exact Or.inl (by simp [h,posted,pick])
  rcases q.kind h with t | ⟨_,a,b,c,v⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨a,b,c,u.marks,u.sends,v,post_sub⟩

theorem post_inside (q : Correct F S g E u) (used : posted F g E M u ≠ []) :
    Proper E M := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr used)
  have v := q.source x (post_sub hx)
  have e : specialDest F g E x = M := (picked.mp hx).2
  rw [← e]
  refine ⟨fun t ht => extensive F _ t (Or.inl ht),?_⟩
  intro eq
  exact v.outside (fun z hz => eq.symm ▸ (show specialDest F g E x z from extensive F _ _ (Or.inr hz)))

theorem five_below (s : System F) (fm : F M) (d : Depth F E 5) (lt : Proper E M) :
    Depth F M 6 ∧ Cover F E M := by
  refine ⟨Depth.next d fm lt,depth_closed F d,fm,lt,?_⟩
  intro A fa ea am
  have := s.cap _ _ (Depth.next (Depth.next d fa ea) fm am)
  omega

theorem Book.paid (q : Book (real L) S g f) (s : System (real L)) (nd : L.Nodup)
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (fm : real L M) (fe : real L E) :
    2 * ((posted (real L) g E M (f E)).length : Int) ≤ bank L S g (f M).marks M E := by
  have v := q E fe
  have u := q M fm
  have b := v.post_block M
  have aux (used : posted (real L) g E M (f E) ≠ []) :
      ((posted (real L) g E M (f E)).length ≤ 1 ∧ LowUnmarked (real L) S E) ∨
        (Depth (real L) M 6 ∧ Cover (real L) E M) := by
    have ne : (f E).sends ≠ [] := by
      intro h
      exact used (by simp [posted,pick,h])
    rcases v.kind ne with ⟨n,t⟩ | ⟨d,_⟩
    · have := b.nd.length_le_of_subset post_sub
      exact Or.inl ⟨by omega,t⟩
    · exact Or.inr (five_below s fm d (post_inside v used))
  apply b.paid s nd p lines u.control
  · by_cases used : posted (real L) g E M (f E) = []
    · exact Or.inr (by simp [used])
    rcases aux used with h | h
    · exact Or.inr h.1
    · exact Or.inl (u.high h.1).1
  · intro used no
    exact (aux used).resolve_right (fun h => no h.2)

#check book_exists
#check Book.paid
#print axioms sheet_exists
#print axioms book_exists
#print axioms Correct.post_block
#print axioms Book.paid
end
end H7Three
