import H7CoreTickets

/-! H7-R13. Geometry of the q=2 account: actual rank-two lines, the
selected complement, identification of its exceptional unselected
generator, disjointness of baseline receipts, and spillover checks.
Ranks count strict edges of the actual omission order. -/
namespace H7QTwo
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M K N : Region α} {S W : List α} {a b h x y z : α}

def pick (S : List α) (D : Region α) := S.filter fun z => decide (D z)
def ext (S : List α) (M : Region α) := pick S (fun z => ¬ M z)
def gap (S : List α) (M E : Region α) := pick S (fun z => M z ∧ ¬ E z)
theorem picked : z ∈ pick S D ↔ z ∈ S ∧ D z := by simp [pick]
theorem exterior : z ∈ ext S M ↔ z ∈ S ∧ ¬ M z := picked
theorem gapped : z ∈ gap S M E ↔ z ∈ S ∧ M z ∧ ¬ E z := picked

structure Line (F : Region α → Prop) (D : Region α) : Prop where
  closed : F D
  low : Depth F D 2
  high : ∀ n, Depth F D n → n ≤ 2

def Thin (F : Region α → Prop) (S : List α) :=
  ∀ D, Line F D → (pick S D).length ≤ 4
structure MaxThin (F : Region α → Prop) (S : List α) : Prop where
  nd : S.Nodup
  thin : Thin F S
  maximal : ∀ h, h ∉ S → ¬ Thin F (h :: S)

theorem MaxThin.four (p : MaxThin F S) (u : h ∉ S) :
    ∃ D, Line F D ∧ D h ∧ (pick S D).length = 4 := by
  apply Classical.byContradiction
  intro no
  apply p.maximal h u
  intro D fd
  have hi := p.thin D fd
  by_cases hd : D h
  · have ne : (pick S D).length ≠ 4 := fun e => no ⟨D,fd,hd,e⟩
    have eq : pick (h :: S) D = h :: pick S D := by simp [pick,hd]
    rw [eq,List.length_cons]; omega
  · simpa [pick,hd] using hi

theorem two_in (nd : W.Nodup) (lo : 2 ≤ W.length) :
    ∃ x y, x ∈ W ∧ y ∈ W ∧ x ≠ y := by
  cases W with
  | nil => simp at lo
  | cons x W =>
    cases W with
    | nil => simp at lo
    | cons y V =>
      exact ⟨x,y,by simp,by simp,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩

theorem two_depth (s : System F) (fd : F D) (dx : D x) (dy : D y) (ne : x ≠ y) :
    Depth F D 2 := by
  have ax : labels [x] x := by simp [labels]
  have z : Proper zero (labels [x]) :=
    ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ ax)⟩
  have q : Proper (labels [x]) D := by
    constructor
    · intro t ht
      have : t = x := by simpa [labels] using ht
      exact this.symm ▸ dx
    · intro e
      have ay : labels [x] y := e.symm ▸ dy
      exact ne (by simpa [labels,eq_comm] using ay)
  exact Depth.next (Depth.next (Depth.base s.bottom) (s.atoms x) z) fd q

/-- Two labels on a line force it in any actual row containing both. -/
theorem Line.force (l : Line F D) (s : System F) (fx : F A)
    (dx : D x) (dy : D y) (ne : x ≠ y) (ax : A x) (ay : A y) : Incl D A := by
  have fp := pair_closed s.good l.closed dx dy
  have dd := two_depth s fp (left _ _ _) (right _ _ _) ne
  have eq : pair F x y = D := by
    apply Classical.byContradiction; intro e
    have := l.high _ (Depth.next dd l.closed ⟨pair_le l.closed dx dy,e⟩)
    omega
  rw [← eq]; exact pair_le fx ax ay

theorem selected_core (s : System F) (p : MaxThin F S)
    (fm : F M) (many : 5 ≤ (pick S (core F M)).length) :
    cl F (labels (pick S (core F M))) = core F M := by
  let R := core F M
  let J := cl F (labels (pick S R))
  have fr : F R := core_closed s.good fm
  have ir : Incl (labels (pick S R)) R := fun _ hz => (picked.mp hz).2
  have fj : F J := s.good _ ⟨R,fr,ir⟩
  have ij : Incl J R := (cl_le_iff F fr).mpr ir
  have np : (pick S R).Nodup := p.nd.sublist List.filter_sublist
  obtain ⟨x,y,hx,hy,ne⟩ := two_in np (by exact Nat.le_trans (by decide) many)
  have sub : Incl (labels (pick S R)) J := extensive _ _
  have d := two_depth s fj (sub _ hx) (sub _ hy) ne
  change J = R
  apply Classical.byContradiction; intro e
  have line : Line F J := by
    refine ⟨fj,d,?_⟩
    intro n dn
    have hi := universal_cap s fm (Depth.next dn fr ⟨ij,e⟩)
    omega
  have le := np.length_le_of_subset (l₂ := pick S J) (fun _ hz =>
    picked.mpr ⟨(picked.mp hz).1,sub _ hz⟩)
  have hi := p.thin J line
  change 5 ≤ (pick S R).length at many
  omega

/-- Exactly q=2: a selected pair generating M with h, and no selected
triple generating M. Neither line escape nor cover properties are inputs. -/
structure Two (F : Region α → Prop) (S : List α) (M : Region α) (a b h : α) : Prop where
  closed : F M
  dk : Depth F (core F M) 3
  aS : a ∈ S
  bS : b ∈ S
  gen : grow F (core F M) [a,b,h] = M
  no3 : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → grow F (core F M) [u,v,w] ≠ M

theorem Two.base (q : Two F S M a b h) (s : System F) : Ticket F M a b h :=
  ticket s q.closed q.dk (core_min s (force_four s q.closed q.dk) q.gen rfl)

theorem Two.unselected (q : Two F S M a b h) : h ∉ S :=
  fun hh => q.no3 a b h q.aS q.bS hh q.gen

theorem Two.contains (q : Two F S M a b h) (s : System F) (sx : x ∈ S) (mx : M x) :
    face F M a b x := by
  apply Classical.byContradiction; intro miss
  have cov := (q.base s).lower
  have sM := step_le cov.high cov.lt.1 mx
  have fs := step_closed s.good cov.high cov.lt.1 mx
  have ne : face F M a b ≠ step F (face F M a b) x :=
    fun e => miss (e.symm ▸ added F _ _)
  exact cov.skip _ fs ⟨step_incl F _ _,ne⟩ ⟨sM,q.no3 a b x q.aS q.bS sx⟩

theorem pick_forces (s : System F) (p : MaxThin F S) (l : Line F D)
    (four : (pick S D).length = 4) (fa : F A) (all : ∀ z ∈ pick S D, A z) :
    Incl D A := by
  have nd : (pick S D).Nodup := p.nd.sublist List.filter_sublist
  obtain ⟨x,y,hx,hy,ne⟩ := two_in nd (by omega)
  exact l.force s fa (picked.mp hx).2 (picked.mp hy).2 ne (all x hx) (all y hy)

/-- Every saturated line through an omitted point of the selected
face contributes four genuinely exterior labels, not just three. -/
theorem Two.escapes (q : Two F S M a b h) (s : System F) (p : MaxThin F S)
    (mx : M x) (miss : ¬ face F M a b x) (l : Line F D)
    (dx : D x) (four : (pick S D).length = 4) :
    pick S D ⊆ ext S M := by
  intro z hz
  obtain ⟨sz,dz⟩ := picked.mp hz
  refine exterior.mpr ⟨sz,?_⟩
  intro mz
  have ne : x ≠ z := fun e => miss (e.symm ▸ q.contains s sz mz)
  have dm := l.force s q.closed dx dz ne mx mz
  have dE := pick_forces s p l four (q.base s).lower.low
    (fun _ hv => q.contains s (picked.mp hv).1 (dm _ (picked.mp hv).2))
  exact miss (dE _ dx)

theorem Two.exterior_four (q : Two F S M a b h) (s : System F) (p : MaxThin F S) :
    4 ≤ (ext S M).length ∧
    ∀ z ∈ ext S M, ¬ Good F (add M z) := by
  obtain ⟨D,l,dh,four⟩ := p.four q.unselected
  have t := q.base s
  have nd : (pick S D).Nodup := p.nd.sublist List.filter_sublist
  have sub := q.escapes s p t.labelM t.missing l dh four
  refine ⟨four ▸ nd.length_le_of_subset sub,?_⟩
  intro z hz good
  obtain ⟨B,fb,i⟩ := good
  have zm := (exterior.mp hz).2
  have ne : M ≠ B := fun e => zm (e.symm ▸ i z (Or.inr rfl))
  have d := core_gap s (force_four s q.closed q.dk) q.dk
  have := s.cap _ _ (Depth.next d fb ⟨fun _ hv => i _ (Or.inl hv),ne⟩)
  omega

theorem subset_equal (nd : W.Nodup) (sub : W ⊆ S) (bound : S.length ≤ W.length) :
    S ⊆ W := by
  intro z zs
  apply Classical.byContradiction; intro no
  have n : (z :: W).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
  have i : z :: W ⊆ S := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e => e.symm ▸ zs) (fun hv' => sub hv')
  have := n.length_le_of_subset i
  rw [List.length_cons] at this
  omega

/-- In the tight complement p=4 the canonical face omits precisely h.
No assumption that the ground is generated by selected points. -/
theorem Two.puncture (q : Two F S M a b h) (s : System F) (p : MaxThin F S)
    (tight : (ext S M).length = 4) :
    face F M a b = (fun z => M z ∧ z ≠ h) := by
  have t := q.base s
  obtain ⟨D,l,dh,four⟩ := p.four q.unselected
  have sub := q.escapes s p t.labelM t.missing l dh four
  have nd : (pick S D).Nodup := p.nd.sublist List.filter_sublist
  have rev := subset_equal nd sub (by omega)
  apply incl_antisymm
  · exact fun z hz => ⟨t.lower.lt.1 z hz,fun e => t.missing (e ▸ hz)⟩
  intro z hz
  obtain ⟨mz,ne⟩ := hz
  apply Classical.byContradiction
  intro miss
  have uz : z ∉ S := fun sz => miss (q.contains s sz mz)
  obtain ⟨K,lk,kz,fk⟩ := p.four uz
  have sK := q.escapes s p mz miss lk kz fk
  have kD := pick_forces s p lk fk l.closed
    (fun _ hy => (picked.mp (rev (sK hy))).2)
  have dM := l.force s q.closed (kD z kz) dh ne mz t.labelM
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (pick S D).length by omega)
  exact (exterior.mp (sub hy)).2 (dM y (picked.mp hy).2)

/-- A label is indispensable if deleting it from the whole available
input prevents generation. This implies it is in every generating set. -/
def Needed (F : Region α → Prop) (E : Region α) (x : α) :=
  E x ∧ cl F (fun z => E z ∧ z ≠ x) ≠ E

/-- The critical redirection to M would need an indispensable unselected
point with its chosen saturated line inside M. For either canonical face
the only candidate is h, and *every* such line leaves M. -/
theorem Two.no_redirect (q : Two F S M a b h) (s : System F)
    (p : MaxThin F S) (many : 5 ≤ (pick S (core F M)).length)
    (t : Ticket F M x y z) (ax : x ∈ S ∨ x = h) (ay : y ∈ S ∨ y = h)
    (u : α) (us : u ∉ S) (need : Needed F (face F M x y) u)
    (l : Line F D) (du : D u) (four : (pick S D).length = 4) :
    ¬ Incl D M := by
  intro dm
  have nh : u ≠ h := by
    intro e
    have r := q.base s
    have sub := q.escapes s p r.labelM r.missing l (e ▸ du) four
    obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (pick S D).length by omega)
    exact (exterior.mp (sub hv)).2 (dm v (picked.mp hv).2)
  let E := face F M x y
  let J := fun v => E v ∧ v ≠ u
  have je : Incl J E := fun _ hv => hv.1
  have fj := s.good J ⟨E,t.lower.low,je⟩
  have ke : Incl (core F M) E :=
    incl_trans (step_incl F _ _) (step_incl F _ _)
  have kj : Incl (core F M) (cl F J) := by
    rw [← selected_core s p q.closed many]
    apply (cl_le_iff F fj).mpr
    intro v hv
    obtain ⟨sv,kv⟩ := picked.mp (show v ∈ pick S (core F M) from hv)
    exact extensive F J v ⟨ke v kv,fun e => us (e ▸ sv)⟩
  have av : ∀ v, E v → v ∈ S ∨ v = h → cl F J v := by
    intro v ev vh
    refine extensive F J v ⟨ev,?_⟩
    intro e
    subst v
    exact vh.elim us nh
  exact need.2 (incl_antisymm ((cl_le_iff F t.lower.low).mpr je)
    (step_le fj (step_le fj kj (av x t.hasA ax)) (av y t.hasB ay)))

/-- Any lower-rank direct special using a particular received label
must have four *distinct* possible received labels, since the sender's
unselected line crosses the recovering face. -/
theorem crossing_four (s : System F) (p : MaxThin F S) (fm : F M) (fe : F E)
    (em : Incl E M) (eu : E x) (us : x ∉ S) (l : Line F D)
    (dx : D x) (four : (pick S D).length = 4) (dz : D z) (gz : z ∈ gap S M E) :
    4 ≤ (gap S M E).length := by
  obtain ⟨sz,mz,ez⟩ := gapped.mp gz
  have ne : x ≠ z := fun e => us (e.symm ▸ sz)
  have dm := l.force s fm dx dz ne (em x eu) mz
  have sub : pick S D ⊆ gap S M E := by
    intro v hv
    obtain ⟨sv,dv⟩ := picked.mp hv
    refine gapped.mpr ⟨sv,dm _ dv,?_⟩
    intro ev
    have different : x ≠ v := fun e => us (e.symm ▸ sv)
    exact ez (l.force s fe dx dv different eu ev z dz)
  have nd : (pick S D).Nodup := p.nd.sublist List.filter_sublist
  exact four ▸ nd.length_le_of_subset sub

/-- Record precisely the geometric properties proved, separating
them from the global multiplicity, sender and weight estimates. -/
structure Book (F : Region α → Prop) (S : List α) (M E H : Region α) : Prop where
  cover : Cover F E M
  source : F H
  strict : Proper H E
  recov : recover F M H = E
  hasLabel : 1 ≤ (gap S M E).length
  pays : ∀ z ∈ gap S M E, step F H z = M ∧ ¬ Cover F H M
  noRedirect : ∀ u, u ∉ S → Needed F E u →
    ∀ D, Line F D → D u → (pick S D).length = 4 → ¬ Incl D M
  crossing : ∀ u, u ∉ S → H u →
    ∀ D, Line F D → D u → (pick S D).length = 4 →
    ∀ z ∈ gap S M E, D z → 4 ≤ (gap S M E).length

theorem Two.book (q : Two F S M a b h) (s : System F)
    (p : MaxThin F S) (many : 5 ≤ (pick S (core F M)).length)
    (t : Ticket F M x y z) (ax : x ∈ S ∨ x = h) (ay : y ∈ S ∨ y = h)
    (sz : z ∈ S) : Book F S M (face F M x y) (pair F x y) := by
  refine ⟨t.lower,t.source,t.below,t.recovered s (left _ _ _) (right _ _ _) t.below.1,
    List.length_pos_iff_exists_mem.mpr ⟨z,gapped.mpr ⟨sz,t.labelM,t.missing⟩⟩,?_,?_,?_⟩
  · intro v hv
    obtain ⟨_,mv,ev⟩ := gapped.mp hv
    exact (t.pays s t.source (left _ _ _) (right _ _ _) t.below mv ev).2
  · intro u us nd D l du four
    exact q.no_redirect s p many t ax ay u us nd l du four
  · intro u us hu D l du four v gv dv
    exact crossing_four s p q.closed t.lower.low t.lower.lt.1 (t.below.1 _ hu)
      us l du four dv gv

/-- Global no-reuse of a given actual pair (H,z) as a baseline
receipt: the pair recovers the upper target and its canonical face. -/
theorem Book.unique (i : Book F S M E A) (j : Book F W N D A)
    (zi : z ∈ gap S M E) (zj : z ∈ gap W N D) : M = N ∧ E = D := by
  have e := (i.pays z zi).1.symm.trans (j.pays z zj).1
  subst N
  exact ⟨rfl,i.recov.symm.trans j.recov⟩

/-- Five selected core labels and only four exterior labels are the
tight geometric subcase singled out by the paper inequalities. -/
theorem actual_q2 (rows : Rows L 6) (bottom : zero ∈ L)
    (atoms : ∀ z, labels [z] ∈ L) (pc : PairCap (real L) 3)
    (p : MaxThin (real L) S) (q : Two (real L) S M a b h)
    (many : 5 ≤ (pick S (core (real L) M)).length)
    (tight : (ext S M).length ≤ 4) :
    (ext S M).length = 4 ∧
    (∀ z ∈ ext S M, ¬ Good (real L) (add M z)) ∧
    face (real L) M a b = (fun z => M z ∧ z ≠ h) ∧
    Book (real L) S M (face (real L) M b h) (pair (real L) b h) ∧
    Book (real L) S M (face (real L) M h a) (pair (real L) h a) ∧
    face (real L) M b h ≠ face (real L) M h a ∧
    pair (real L) b h ≠ pair (real L) h a := by
  have s := of_rows rows bottom atoms pc
  obtain ⟨bound,tops⟩ := q.exterior_four s p
  have t := Nat.le_antisymm tight bound
  have mn := core_min s (force_four s q.closed q.dk) q.gen rfl
  have rot := rotate s q.closed q.dk mn
  have u := ticket s q.closed q.dk rot
  have v := ticket s q.closed q.dk (rotate s q.closed q.dk rot)
  exact ⟨t,tops,q.puncture s p t,
    q.book s p many u (Or.inl q.bS) (Or.inr rfl) q.aS,
    q.book s p many v (Or.inr rfl) (Or.inl q.aS) q.bS,u.disjoint v⟩

#check Two.exterior_four
#check Two.puncture
#check Book.unique
#check actual_q2
#print axioms MaxThin.four
#print axioms Line.force
#print axioms selected_core
#print axioms Two.contains
#print axioms Two.exterior_four
#print axioms Two.puncture
#print axioms Two.no_redirect
#print axioms crossing_four
#print axioms Book.unique
#print axioms actual_q2
end
end H7QTwo
