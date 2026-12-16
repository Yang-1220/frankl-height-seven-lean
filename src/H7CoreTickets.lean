import H7Core

/-! Canonical lower covers and actual non-cover receipts at core rank
three. Recovery from any witness above its two generator labels is
proved, not assumed. The input has no special-sender or global ledger
hypothesis. -/
namespace H7Core
open FranklGenerators H7Exchange H7RankCap H7Saturation Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {M D A B E H : Region α} {a b c x : α} {r : Nat}

theorem lift_rank (d : Depth F A r) (fb : F B) (i : Incl A B) : Depth F B r := by
  by_cases e : A = B
  · exact e ▸ d
  · exact shorten (Depth.next d fb ⟨i,e⟩) (by omega)

/-- The hypothesis on M's depth can be dropped entirely. -/
theorem force_four (s : System F) (fm : F M) (dk : Depth F (core F M) 3) :
    Depth F M 4 := by
  obtain ⟨x,_,kx,_,_⟩ := two_points (shorten dk (by decide))
  have zm : Proper zero M :=
    ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ kx.1)⟩
  obtain ⟨E,cover,_⟩ := cofinal s.cap fm s.bottom zm
  have ke : Incl (core F M) E := fun _ h => h.2 E cover
  exact Depth.next (lift_rank dk cover.low ke) fm cover.lt

theorem universal_cap (s : System F) (fm : F M) (d : Depth F (core F M) r) :
    r ≤ 3 := by
  by_cases h : 3 ≤ r
  · exact core_cap s (force_four s fm (shorten d h)) d
  · omega

/-- No strict lower flat, canonical or otherwise, can retain the whole
rank-three core in its own core. -/
theorem no_retention (s : System F) (fm : F M) (dk : Depth F (core F M) 3)
    (fe : F E) (em : Proper E M) : ¬ Incl (core F M) (core F E) := by
  intro retained
  have de := lift_rank dk (core_closed s.good fe) retained
  have := s.cap _ _ (Depth.next (core_gap s (force_four s fe de) de) fm em)
  omega

def stage (F : Region α → Prop) (M : Region α) (a : α) :=
  step F (core F M) a
def face (F : Region α → Prop) (M : Region α) (a b : α) :=
  step F (stage F M a) b
def recover (F : Region α → Prop) (M H : Region α) :=
  cl F (fun z => H z ∨ core F M z)

structure Ticket (F : Region α → Prop) (M : Region α) (a b c : α) : Prop where
  first : Depth F (stage F M a) 4
  second : Depth F (face F M a b) 5
  lower : Cover F (face F M a b) M
  notRetained : ¬ Incl (core F M) (core F (face F M a b))
  hasA : face F M a b a
  hasB : face F M a b b
  missing : ¬ face F M a b c
  before : ¬ stage F M a b
  outside : ¬ core F M a
  source : F (pair F a b)
  below : Proper (pair F a b) (face F M a b)
  labelM : M c

theorem ticket (s : System F) (fm : F M) (dk : Depth F (core F M) 3)
    (mn : Minimum F (core F M) M [a,b,c]) : Ticket F M a b c := by
  have ks := depth_closed F dk
  have gen : step F (face F M a b) c = M := mn.1
  have es : Incl (face F M a b) M := by
    have tmp := step_incl F (face F M a b) c
    rw [gen] at tmp
    exact tmp
  have se : Incl (stage F M a) (face F M a b) := step_incl F _ _
  have mem := minimum_in_target F fm mn
  have ma := mem a (by simp)
  have mb := mem b (by simp)
  have mc := mem c (by simp)
  have fa : F (stage F M a) := step_closed s.good fm (core_le F M) ma
  have fe : F (face F M a b) := step_closed s.good fm (incl_trans se es) mb
  have ak := minimum_outside F s.good ks fm mn a (by simp)
  have bs : ¬ stage F M a b :=
    minimum_outside F s.good fa fm (tail_minimum F mn) b (by simp)
  have ce : ¬ face F M a b c :=
    minimum_outside F s.good fe fm (tail_minimum F (tail_minimum F mn)) c (by simp)
  have aa : stage F M a a := added F _ _
  have eb : face F M a b b := added F _ _
  have ea := se _ aa
  have da := Depth.next dk fa
    (show Proper (core F M) (stage F M a) from
      ⟨step_incl F _ _,fun e => ak (e.symm ▸ aa)⟩)
  have de := Depth.next da fe ⟨se,fun e => bs (e.symm ▸ eb)⟩
  have em : Proper (face F M a b) M := ⟨es,fun e => ce (e.symm ▸ mc)⟩
  have cover : Cover F (face F M a b) M := by
    refine ⟨fe,fm,em,?_⟩
    intro B fb eb' bm
    have := s.cap _ _ (Depth.next (Depth.next de fb eb') fm bm)
    omega
  have fp := pair_closed s.good fe ea eb
  have ne : a ≠ b := fun e => bs (e ▸ aa)
  have lt : Proper (pair F a b) (face F M a b) := by
    refine ⟨pair_le fe ea eb,?_⟩
    intro e
    have hp : Depth F (pair F a b) 5 := e.symm ▸ de
    have := s.pc _ _ ne fp _ hp
    omega
  exact ⟨da,de,cover,no_retention s fm dk fe em,ea,eb,ce,bs,ak,fp,lt,mc⟩

theorem rotate (s : System F) (fm : F M) (dk : Depth F (core F M) 3)
    (mn : Minimum F (core F M) M [a,b,c]) :
    Minimum F (core F M) M [b,c,a] := by
  apply core_min s (force_four s fm dk) _ rfl
  have e : withLabels (core F M) [b,c,a] = withLabels (core F M) [a,b,c] := by
    funext z
    simp [withLabels,or_assoc,or_left_comm,or_comm]
  have i : Incl (withLabels (core F M) [a,b,c]) M :=
    (grow_le_iff F fm _ _).mp (by rw [mn.1]; exact incl_refl M)
  rw [grow_eq_cl F s.good (depth_closed F dk) fm _ (e.symm ▸ i),e,
    ← grow_eq_cl F s.good (depth_closed F dk) fm _ i]
  exact mn.1

/-- A witness H for a,b determines the canonical cover. A single H
cannot be used for a different canonical cover at the same target. -/
theorem Ticket.recovered (t : Ticket F M a b c) (s : System F)
    (ha : H a) (hb : H b) (he : Incl H (face F M a b)) :
    recover F M H = face F M a b := by
  have fe := t.lower.low
  have ke : Incl (core F M) (face F M a b) :=
    incl_trans (step_incl F _ _) (step_incl F _ _)
  have i : Incl (fun z => H z ∨ core F M z) (face F M a b) :=
    fun z h => h.elim (he z) (ke z)
  have fr : F (recover F M H) := s.good _ ⟨_,fe,i⟩
  have hr : Incl H (recover F M H) := fun z hz => extensive F _ z (Or.inl hz)
  have kr : Incl (core F M) (recover F M H) := fun z hz => extensive F _ z (Or.inr hz)
  exact incl_antisymm ((cl_le_iff _ fe).mpr i)
    (step_le fr (step_le fr kr (hr _ ha)) (hr _ hb))

/-- Every label outside that cover recovers the actual target from H
by a single step. H is genuinely not a lower cover, not a second
use of the canonical cover. -/
theorem Ticket.pays (t : Ticket F M a b c) (s : System F)
    (fh : F H) (ha : H a) (hb : H b) (lt : Proper H (face F M a b))
    (mx : M x) (ex : ¬ face F M a b x) :
    F H ∧ step F H x = M ∧ ¬ Cover F H M := by
  have top := t.lower
  have hm := incl_trans lt.1 top.lt.1
  have fx := step_closed s.good top.high hm mx
  refine ⟨fh,?_,fun c' => c'.skip _ top.low lt top.lt⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨B,cov,xb⟩ := cofinal s.cap top.high fx ⟨step_le top.high hm mx,ne⟩
  have eb : Incl (face F M a b) B := by
    rw [← t.recovered s ha hb lt.1]
    apply (cl_le_iff _ cov.low).mpr
    intro z hz
    exact hz.elim (fun q => xb z (step_incl F H x _ q)) (fun q => q.2 _ cov)
  have ne' : face F M a b ≠ B :=
    fun e => ex (e.symm ▸ xb _ (added F H x))
  exact top.skip _ cov.low ⟨eb,ne'⟩ cov.lt

/-- In any witness containing the two fixed generator labels, those two
labels force two strict increments over any closed row in H ∩ core(M).
In particular this applies to the actual intersection by meet closure. -/
theorem Ticket.gap (t : Ticket F M a b c) (s : System F)
    (fh : F H) (ha : H a) (hb : H b)
    (d : Depth F D r) (dh : Incl D H) (dk : Incl D (core F M)) :
    Depth F H (r+2) := by
  have da : ¬ D a := fun h => t.outside (dk a h)
  have fa := step_closed s.good fh dh ha
  have sb : ¬ step F D a b := by
    intro h
    have dk' : Incl D (stage F M a) := incl_trans dk (step_incl F _ _)
    exact t.before (step_le (depth_closed F t.first) dk' (added F _ _) _ h)
  have i : Proper D (step F D a) := ⟨step_incl F _ _,fun e => da (e.symm ▸ added F D a)⟩
  have j : Proper (step F D a) H := ⟨step_le fh dh ha,fun e => sb (e.symm ▸ hb)⟩
  exact Depth.next (Depth.next d fa i) fh j

theorem Ticket.baseline (t : Ticket F M a b c) (s : System F) :
    step F (pair F a b) c = M ∧ ¬ Cover F (pair F a b) M := by
  exact (t.pays s t.source (left _ _ _) (right _ _ _) t.below t.labelM t.missing).2

theorem Ticket.disjoint (t : Ticket F M a b c) (u : Ticket F M b c a) :
    face F M a b ≠ face F M b c ∧ pair F a b ≠ pair F b c := by
  constructor
  · exact fun e => t.missing (e.symm ▸ u.hasB)
  · intro e
    have h : pair F a b c := e.symm ▸ (show pair F b c c from right F b c)
    exact t.missing (t.below.1 c h)

/-- Real finite-row interface: the rank of M, the generating triple,
its three different rank-five covers, and its distinct baseline rows
are conclusions. There is no assumption on hitting number or triples. -/
theorem actual_core_three (rows : Rows L 6) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3) (ml : M ∈ L)
    (dk : Depth (real L) (core (real L) M) 3) :
    Depth (real L) M 6 ∧
    (∀ E ∈ L, Proper E M → ¬ Incl (core (real L) M) (core (real L) E)) ∧
    ∃ a b c, Minimum (real L) zero M [a,b,c] ∧
      Minimum (real L) (core (real L) M) M [a,b,c] ∧ [a,b,c].Nodup ∧
      (∀ x ∈ [a,b,c], ¬ core (real L) M x) ∧
      Ticket (real L) M a b c ∧ Ticket (real L) M b c a ∧ Ticket (real L) M c a b ∧
      [face (real L) M a b,face (real L) M b c,face (real L) M c a].Nodup ∧
      [pair (real L) a b,pair (real L) b c,pair (real L) c a].Nodup := by
  have s := of_rows rows bottom atoms pc
  have fm : real L M := ml
  obtain ⟨d,a,b,c,ord,mn,nd,out⟩ := core_three s (force_four s fm dk) dk
  have rot := rotate s fm dk mn
  have t := ticket s fm dk mn
  have u := ticket s fm dk rot
  have v := ticket s fm dk (rotate s fm dk rot)
  obtain ⟨ab,pab⟩ := t.disjoint u
  obtain ⟨bc,pbc⟩ := u.disjoint v
  obtain ⟨ca,pca⟩ := v.disjoint t
  refine ⟨d,fun _ fe => no_retention s fm dk fe,a,b,c,ord,mn,nd,out,t,u,v,?_,?_⟩
  · simp [ab,bc,Ne.symm ca]
  · simp [pab,pbc,Ne.symm pca]

#check universal_cap
#check actual_core_three
#check Ticket.recovered
#check Ticket.pays
#check Ticket.gap
#print axioms universal_cap
#print axioms no_retention
#print axioms ticket
#print axioms rotate
#print axioms Ticket.recovered
#print axioms Ticket.pays
#print axioms Ticket.gap
#print axioms Ticket.baseline
#print axioms actual_core_three
end
end H7Core
