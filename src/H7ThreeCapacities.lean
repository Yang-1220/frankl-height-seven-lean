import H7ThreeLow

/-! Cardinalities of actual escaping lines and their selected increments.
One, two or three special instructions of one sender require no abstract
capacity assumption: they supply at least 3, 5, 6 distinct selected points,
respectively, in any envelope containing their selected lines. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}


theorem Special.escapes (u : Special F S g M x) (s : System F)
    (lines : ChoiceLines F S g) :
    pick S (g x) ⊆ ext S M := by
  intro z hz
  exact exterior.mpr ⟨(picked.mp hz).1,(u.arrives s lines hz).1⟩

theorem Special.increments (u : Special F S g M x) (s : System F)
    (lines : ChoiceLines F S g) (land : specialDest F g M x = N) :
    pick S (g x) ⊆ gap S N M := by
  intro z hz
  obtain ⟨nz,eq⟩ := u.arrives s lines hz
  exact gapped.mpr ⟨(picked.mp hz).1,(eq.trans land) ▸ added F M z,nz⟩

theorem Special.at_least_three (u : Special F S g M x) (p : Selection F S)
    (lines : ChoiceLines F S g) (env : pick S (g x) ⊆ T) :
    3 ≤ T.length := by
  have nd : (pick S (g x)).Nodup := p.nd.sublist List.filter_sublist
  have h := nd.length_le_of_subset env
  rw [(lines x u.unselected).2.2] at h
  exact h

theorem Special.two_fresh (u : Special F S g M x) (v : Special F S g M y)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g) (xy : x ≠ y) :
    ∃ a b, a ∈ pick S (g y) ∧ b ∈ pick S (g y) ∧ a ≠ b ∧ ¬ g x a ∧ ¬ g x b := by
  obtain ⟨ly,dy,ty⟩ := lines y v.unselected
  obtain ⟨a,b,ha,hb,da,db,ab⟩ := exterior_line s p (lines x u.unselected).1.closed
    ly dy (u.no_other s lines v.label xy) ty
  obtain ⟨sa,na⟩ := exterior.mp ha
  obtain ⟨sb,nb⟩ := exterior.mp hb
  exact ⟨a,b,picked.mpr ⟨sa,da⟩,picked.mpr ⟨sb,db⟩,ab,na,nb⟩

theorem Special.one_fresh (u : Special F S g M x) (v : Special F S g M y)
    (w : Special F S g M z) (s : System F) (p : Selection F S)
    (lines : ChoiceLines F S g) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ t, t ∈ pick S (g z) ∧ ¬ g x t ∧ ¬ g y t := by
  obtain ⟨a,b,ha,hb,ab,na,nb⟩ := u.two_fresh w s p lines xz
  by_cases ya : g y a
  · refine ⟨b,hb,nb,?_⟩
    intro yb
    obtain ⟨lz,dz,_⟩ := lines z w.unselected
    have sub := lz.force s (lines y v.unselected).1.closed
      (picked.mp ha).2 (picked.mp hb).2 ab ya yb
    exact v.no_other s lines w.label yz (sub z dz)
  · exact ⟨a,ha,na,ya⟩

theorem Special.five_list (u : Special F S g M x) (v : Special F S g M y)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g) (xy : x ≠ y) :
    ∃ W : List α, W.Nodup ∧ W.length = 5 ∧
      ∀ z ∈ W, z ∈ pick S (g x) ∨ z ∈ pick S (g y) := by
  obtain ⟨a,b,ha,hb,ab,na,nb⟩ := u.two_fresh v s p lines xy
  have nd : (pick S (g x)).Nodup := p.nd.sublist List.filter_sublist
  have outa : a ∉ pick S (g x) := fun h => na (picked.mp h).2
  have outb : b ∉ pick S (g x) := fun h => nb (picked.mp h).2
  refine ⟨a :: b :: pick S (g x),by simp [nd,ab,outa,outb],
    by simp [(lines x u.unselected).2.2],?_⟩
  intro t ht
  simp only [List.mem_cons] at ht
  rcases ht with rfl | rfl | h
  · exact Or.inr ha
  · exact Or.inr hb
  · exact Or.inl h

theorem Special.at_least_five (u : Special F S g M x) (v : Special F S g M y)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g) (xy : x ≠ y)
    (envx : pick S (g x) ⊆ T) (envy : pick S (g y) ⊆ T) :
    5 ≤ T.length := by
  obtain ⟨W,nd,len,sub⟩ := u.five_list v s p lines xy
  have e : W ⊆ T := fun z h => (sub z h).elim (fun q => envx q) (fun q => envy q)
  exact len ▸ nd.length_le_of_subset e

theorem Special.at_least_six (u : Special F S g M x) (v : Special F S g M y)
    (w : Special F S g M z) (s : System F) (p : Selection F S)
    (lines : ChoiceLines F S g) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (envx : pick S (g x) ⊆ T) (envy : pick S (g y) ⊆ T) (envz : pick S (g z) ⊆ T) :
    6 ≤ T.length := by
  obtain ⟨W,nd,len,sub⟩ := u.five_list v s p lines xy
  obtain ⟨t,ht,nx,ny⟩ := u.one_fresh v w s p lines xz yz
  have out : t ∉ W := fun h => (sub t h).elim (fun m => nx (picked.mp m).2)
    (fun m => ny (picked.mp m).2)
  have e : t :: W ⊆ T := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hw
    · exact envz ht
    · exact (sub a hw).elim (fun q => envx q) (fun q => envy q)
  have b := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset e
  simpa [len] using b

/-- Selected exterior count when at most one of the three canonical
generators is selected. No rank-three-core bound is smuggled in here. -/
theorem TriplePlan.exterior_five (q : TriplePlan F S g M r a b c)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (few : selectedCount S a b c ≤ 1) : 5 ≤ (ext S M).length := by
  have lo : 2 ≤ (ext [a,b,c] (labels S)).length := by
    have e := (selected_triple_counts S a b c).2
    omega
  obtain ⟨x,y,hx,hy,ne⟩ := two_in (show (ext [a,b,c] (labels S)).Nodup from
    q.nd.sublist List.filter_sublist) lo
  have u := q.sends (exterior.mp hx).1 (exterior.mp hx).2
  have v := q.sends (exterior.mp hy).1 (exterior.mp hy).2
  exact u.at_least_five v s p lines ne (u.escapes s lines) (v.escapes s lines)

/-- Any set of up to three distinct special claims to one target
has room for two half-units per claim among its selected increments. -/
theorem special_capacity (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (nd : T.Nodup) (size : T.length ≤ 3)
    (all : ∀ x ∈ T, Special F S g M x ∧ specialDest F g M x = N) :
    2 * T.length ≤ (gap S N M).length ∧
      (T ≠ [] → T.length + 2 ≤ (gap S N M).length) := by
  have on (z : α) (hz : z ∈ T) : pick S (g z) ⊆ gap S N M :=
    (all z hz).1.increments s lines (all z hz).2
  cases T with
  | nil => simp
  | cons x T =>
    have u := (all x (by simp)).1
    have gx := on x (by simp)
    cases T with
    | nil =>
      have := u.at_least_three p lines gx
      simp; omega
    | cons y T =>
      have v := (all y (by simp)).1
      have gy := on y (by simp)
      have xy : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      cases T with
      | nil =>
        have := u.at_least_five v s p lines xy gx gy
        simp; omega
      | cons z T =>
        have w := (all z (by simp)).1
        have gz := on z (by simp)
        have xz : x ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have yz : y ≠ z := fun e =>
          (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
        have := u.at_least_six v w s p lines xy xz yz gx gy gz
        simp only [List.length_cons] at size
        simp; omega

#check special_capacity
#check TriplePlan.exterior_five
#print axioms Special.two_fresh
#print axioms Special.one_fresh
#print axioms Special.at_least_five
#print axioms Special.at_least_six
#print axioms TriplePlan.exterior_five
#print axioms special_capacity
end
end H7Three
