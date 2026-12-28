import H7ThreeFaces

/-! A single globally chosen line system yields all local offers for a
rank-five row with rank-two core. A plan is constructed, not assumed.
The selection is from actual labels and the chosen directions are the
three canonical faces. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}


structure Offer (F : Region α → Prop) (S : List α) (g : α → Region α)
    (M : Region α) (r : Nat) (a b c : α) : Prop where
  dir : Direction F M r a b c
  mark : c ∈ S → ∃ H, Recovery F M (face F M a b) H ∧ Mark F S M H c
  send : c ∉ S → Special F S g M c

theorem Best.offer (q : Best F S M a b c) (d : GapRow F M r)
    (p : Selection F S) (lines : ChoiceLines F S g) :
    Offer F S g M r a b c := by
  have f := q.direction d
  refine ⟨f,?_,?_⟩
  · intro cs
    obtain ⟨H,_,v⟩ := recovery_exists d.sys.good f.lower f.nr
    exact ⟨H,v,cs,v.pays d.sys.good d.sys.cap f.mc f.nc⟩
  · intro out
    obtain ⟨line,dc,t⟩ := lines c out
    refine ⟨d.closed,f.mc,fun k => f.nc (f.kh _ k),out,?_⟩
    intro i
    obtain ⟨u,_,hu,_,du,_,_⟩ := exterior_line d.sys p f.lower.low line dc f.nc t
    obtain ⟨su,nu⟩ := exterior.mp hu
    exact nu (q.unselected_contains d out su (i u du))

structure TriplePlan (F : Region α → Prop) (S : List α) (g : α → Region α)
    (M : Region α) (r : Nat) (a b c : α) : Prop where
  best : Best F S M a b c
  nd : [a,b,c].Nodup
  faces : [face F M a b,face F M b c,face F M c a].Nodup
  independent : ∀ D, Line F D → D a → D b → D c → False
  payC : Offer F S g M r a b c
  payA : Offer F S g M r b c a
  payB : Offer F S g M r c a b

theorem GapRow.plan (d : GapRow F M r) (p : Selection F S)
    (lines : ChoiceLines F S g) : ∃ a b c, TriplePlan F S g M r a b c := by
  obtain ⟨a,b,c,q⟩ := d.best_triple S
  exact ⟨a,b,c,q,q.nd d,q.distinct_faces d,fun _ l => q.no_line d l,
    q.offer d p lines,(q.rotate d).offer d p lines,((q.rotate d).rotate d).offer d p lines⟩

theorem Offer.local_unit (u : Offer F S g M r a b c) (cs : c ∈ S) :
    ∃ E H, Recovery F M E H ∧ Mark F S M H c ∧ ¬ E c ∧ E a ∧ E b := by
  obtain ⟨H,v,t⟩ := u.mark cs
  exact ⟨_,H,v,t,u.dir.nc,u.dir.ha,u.dir.hb⟩

theorem TriplePlan.sends (q : TriplePlan F S g M r a b c)
    (inX : x ∈ [a,b,c]) (out : x ∉ S) : Special F S g M x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inX
  rcases inX with rfl | rfl | rfl
  · exact q.payA.send out
  · exact q.payB.send out
  · exact q.payC.send out

theorem TriplePlan.marks (q : TriplePlan F S g M r a b c)
    (inX : x ∈ [a,b,c]) (xs : x ∈ S) :
    ∃ E H, Recovery F M E H ∧ Mark F S M H x ∧ ¬ E x ∧
      ∀ y ∈ [a,b,c], y ≠ x → E y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inX
  rcases inX with rfl | rfl | rfl
  · obtain ⟨E,H,v,t,n,eb,ec⟩ := q.payA.local_unit xs
    exact ⟨E,H,v,t,n,by simp [eb,ec]⟩
  · obtain ⟨E,H,v,t,n,ec,ea⟩ := q.payB.local_unit xs
    exact ⟨E,H,v,t,n,by simp [ea,ec]⟩
  · obtain ⟨E,H,v,t,n,ea,eb⟩ := q.payC.local_unit xs
    exact ⟨E,H,v,t,n,by simp [ea,eb]⟩

theorem Special.no_other (u : Special F S g M x) (s : System F)
    (lines : ChoiceLines F S g) (my : M y) (ne : x ≠ y) : ¬ g x y := by
  intro h
  obtain ⟨l,dx,_⟩ := lines x u.unselected
  exact u.outside (l.force s u.closed dx h ne u.label my)

theorem Special.distinct (u : Special F S g M x) (v : Special F S g M y)
    (s : System F) (lines : ChoiceLines F S g) (ne : x ≠ y) : g x ≠ g y :=
  fun e => u.no_other s lines v.label ne (e.symm ▸ (lines y v.unselected).2.1)

/-- The two lists of actually selected units have the required cardinalities.
Their union is a subcollection of the independent triple; distinct special
labels produce distinct sending lines. -/
structure LinePlan (F : Region α → Prop) (S : List α) (g : α → Region α)
    (M : Region α) (a b c : α) (marks sends : List α) : Prop where
  basis : TriplePlan F S g M 2 a b c
  markND : marks.Nodup
  sendND : sends.Nodup
  bill : marks.length + sends.length = (pick S (core F M)).length
  credits : marks.length = min (pick S (core F M)).length (selectedCount S a b c)
  debits : sends.length = (pick S (core F M)).length - selectedCount S a b c
  mark : ∀ x ∈ marks, x ∈ [a,b,c] ∧ x ∈ S
  send : ∀ x ∈ sends, x ∈ [a,b,c] ∧ x ∉ S

variable {S' : List α}

theorem LinePlan.available (q : LinePlan F S g M a b c T S') (hx : x ∈ T) :
    ∃ E H, Recovery F M E H ∧ Mark F S M H x ∧ ¬ E x ∧
      ∀ y ∈ T, y ≠ x → E y := by
  obtain ⟨lx,sx⟩ := q.mark _ hx
  obtain ⟨E,H,r,t,n,others⟩ := q.basis.marks lx sx
  exact ⟨E,H,r,t,n,fun y hy => others y (q.mark _ hy).1⟩

theorem LinePlan.special (q : LinePlan F S g M a b c T S') (hx : x ∈ S') :
    Special F S g M x :=
  q.basis.sends (q.send _ hx).1 (q.send _ hx).2

theorem LinePlan.distinct (q : LinePlan F S g M a b c T S') (s : System F)
    (lines : ChoiceLines F S g) (hx : x ∈ S') (hy : y ∈ S') (ne : x ≠ y) :
    g x ≠ g y := (q.special hx).distinct (q.special hy) s lines ne

theorem LinePlan.thin (q : LinePlan F S g M a b c T S') (l : Line F D) :
    (pick T D).length ≤ 2 := by
  have nd : (pick T D).Nodup := q.markND.sublist List.filter_sublist
  have sub : pick T D ⊆ [a,b,c] := fun _ h => (q.mark _ (picked.mp h).1).1
  apply Classical.byContradiction; intro no
  have rev := subset_equal nd sub (by simp; omega)
  exact q.basis.independent D l (picked.mp (rev (by simp : a ∈ [a,b,c]))).2
    (picked.mp (rev (by simp : b ∈ [a,b,c]))).2 (picked.mp (rev (by simp : c ∈ [a,b,c]))).2

theorem selected_triple_counts (S : List α) (a b c : α) :
    (pick [a,b,c] (labels S)).length = selectedCount S a b c ∧
    (ext [a,b,c] (labels S)).length + selectedCount S a b c = 3 := by
  by_cases sa : a ∈ S <;> by_cases sb : b ∈ S <;> by_cases sc : c ∈ S <;>
    simp [ext,pick,labels,selectedCount,hit,sa,sb,sc]

theorem line_plan (s : System F) (fm : F M) (high : ∀ n, Depth F M n → n ≤ 5)
    (dk : Depth F (core F M) 2) (p : Selection F S) (lines : ChoiceLines F S g) :
    Depth F M 5 ∧ Line F (core F M) ∧
    ∃ a b c marks sends, LinePlan F S g M a b c marks sends := by
  have d : GapRow F M 2 := ⟨s,fm,by decide,dk,high⟩
  have coreLine : Line F (core F M) := ⟨depth_closed _ dk,dk,d.core_cap⟩
  have limit := p.thin _ coreLine
  obtain ⟨a,b,c,q⟩ := d.plan p lines
  let bill := (pick S (core F M)).length
  let U := pick [a,b,c] (labels S)
  let V := ext [a,b,c] (labels S)
  let count := selectedCount S a b c
  have hu : U.length = count := (selected_triple_counts S a b c).1
  have hv : V.length + count = 3 := (selected_triple_counts S a b c).2
  have nu : U.Nodup := q.nd.sublist List.filter_sublist
  have nv : V.Nodup := q.nd.sublist List.filter_sublist
  have b3 : bill ≤ 3 := limit
  refine ⟨d.depth,coreLine,a,b,c,U.take bill,V.take (bill-count),q,
    nu.sublist (List.take_sublist _ _),nv.sublist (List.take_sublist _ _),?_,?_,?_,?_,?_⟩
  · change (U.take bill).length + (V.take (bill-count)).length = bill
    rw [List.length_take,List.length_take]
    omega
  · change (U.take bill).length = min bill count
    rw [List.length_take,hu]
  · change (V.take (bill-count)).length = bill-count
    rw [List.length_take]
    omega
  · intro x h
    exact picked.mp (List.mem_of_mem_take h)
  · intro x h
    exact exterior.mp (List.mem_of_mem_take h)

theorem actual_line_plan (rows : Rows L 6) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3) (mm : M ∈ L)
    (high : ∀ n, Depth (real L) M n → n ≤ 5)
    (dk : Depth (real L) (core (real L) M) 2)
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g) :
    Depth (real L) M 5 ∧ Line (real L) (core (real L) M) ∧
    ∃ a b c marks sends, LinePlan (real L) S g M a b c marks sends :=
  line_plan (of_rows rows bottom atoms pc) mm high dk p lines

#check actual_line_plan
#check LinePlan.available
#check LinePlan.special
#print axioms Best.offer
#print axioms GapRow.plan
#print axioms TriplePlan.marks
#print axioms LinePlan.available
#print axioms LinePlan.distinct
#print axioms LinePlan.thin
#print axioms actual_line_plan
end
end H7Three
