import H7ThreeCapacities

/-! The tight p=3 case, canonical rank-six noncover units and protection
from low-rank special use. The top of the original omission family is
not itself an actual destination row. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}


theorem own_top (rows : Rows L 6) (d : Depth (real L) M 6) (nz : ¬ M z) :
    dest L M z = top := by
  rcases List.mem_cons.mp (destination rows M z) with e | m
  · exact e
  have ne : M ≠ dest L M z := fun e => nz (e.symm ▸ (show dest L M z z from added _ _ _))
  have := rows.height _ _ (Depth.next d m ⟨step_incl _ _ _,ne⟩)
  omega

theorem Special.all_exterior (u : Special F S g M x)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (tight : (ext S M).length = 3) : ext S M ⊆ pick S (g x) := by
  have nd : (pick S (g x)).Nodup := p.nd.sublist List.filter_sublist
  exact subset_equal nd (u.escapes s lines) (by rw [tight,(lines x u.unselected).2.2]; omega)

/-- A rank-six external maximal line with just three selected exterior
labels forces *all* its selected exterior extensions of E to the top
whenever E already contains x and misses fewer than three selected points
of M. The argument in fact has no depth condition on E or M. -/
theorem tight_top (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (u : Special (real L) S g M x) (ex : E x) (tight : (ext S M).length = 3)
    (small : (gap S M E).length < 3) (hz : z ∈ ext S M) : dest L E z = top := by
  rcases List.mem_cons.mp (destination rows E z) with e | m
  · exact e
  let N := dest L E z
  have fn : real L N := m
  obtain ⟨line,dx,_⟩ := lines x u.unselected
  have all := u.all_exterior s p lines tight
  obtain ⟨zs,dz⟩ := picked.mp (all hz)
  have xz : x ≠ z := fun e => u.unselected (e.symm ▸ zs)
  have en : Incl E N := step_incl _ _ _
  have dn : Incl (g x) N := line.force s fn dx dz xz (en _ ex) (added _ _ _)
  have sub : ext S N ⊆ gap S M E := by
    intro y hy
    obtain ⟨ys,ny⟩ := exterior.mp hy
    have my : M y := by
      apply Classical.byContradiction; intro no
      exact ny (dn y (picked.mp (all (exterior.mpr ⟨ys,no⟩))).2)
    exact gapped.mpr ⟨ys,my,fun ey => ny (en _ ey)⟩
  have nd : (ext S N).Nodup := p.nd.sublist List.filter_sublist
  have b := nd.length_le_of_subset sub
  have c : 3 ≤ (ext S N).length := three_exterior rows weak s p m
  omega

def LowUnmarked (F : Region α → Prop) (S : List α) (H : Region α) :=
  (∀ n, Depth F H n → n ≤ 4) ∧ (∃ x ∈ S, core F H x) ∧ ¬ CanMark F S H

theorem pair_not_core (s : System F) (fp : F (pair F a b)) (ab : a ≠ b) :
    ¬ core F (pair F a b) a := by
  intro k
  have sub : Incl (labels [b]) (pair F a b) := by
    intro x h
    have e : x = b := by simpa [labels] using h
    exact e.symm ▸ right F a b
  have ne : labels [b] ≠ pair F a b := by
    intro h
    exact ab (by simpa [labels] using (show labels [b] a from h.symm ▸ left _ _ _))
  obtain ⟨E,c,i⟩ := cofinal s.cap fp (s.atoms b) ⟨sub,ne⟩
  exact c.lt.2 (incl_antisymm c.lt.1 (pair_le c.low (k.2 E c) (i b (by simp [labels]))))

theorem pair_safe (s : System F) (fp : F (pair F a b)) (ab : a ≠ b)
    (as' : a ∈ S) : ¬ LowUnmarked F S (pair F a b) := by
  rintro ⟨_,⟨x,xs,k⟩,no⟩
  have ma := H7Exchange.left F a b
  obtain ⟨E,c,ne⟩ := cover_without ma (pair_not_core s fp ab)
  obtain ⟨H,_,v⟩ := recovery_exists s.good c (low_nonretained s fp (s.pc a b ab fp) k c)
  exact no ⟨E,H,a,v,⟨as',v.pays s.good s.cap ma ne⟩,ne⟩

structure Guard (F : Region α → Prop) (S : List α) (M : Region α) (a b c : α) : Prop where
  selected : c ∈ S
  lower : Cover F (face F M a b) M
  missing : ¬ face F M a b c
  inside : M c
  baseline : Recovery F M (face F M a b) (pair F a b)
  safe : ¬ LowUnmarked F S (pair F a b)
  units : ∀ z, M z → ¬ face F M a b z → NoncoverUnit F M (pair F a b) z

theorem Best.guard (q : Best F S M a b c) (d : GapRow F M 3)
    (many : 2 ≤ selectedCount S a b c) (cs : c ∈ S) : Guard F S M a b c := by
  have t := H7Core.ticket d.sys d.closed d.dk (q.minimal d)
  have recH : Recovery F M (face F M a b) (pair F a b) :=
    ⟨t.lower,t.source,t.below,t.recovered d.sys (left _ _ _) (right _ _ _) t.below.1⟩
  have ab : a ≠ b := fun e => (List.nodup_cons.mp (q.nd d)).1 (by simp [e])
  have guardH : ¬ LowUnmarked F S (pair F a b) := by
    by_cases sa : a ∈ S
    · exact pair_safe d.sys t.source ab sa
    have sb : b ∈ S := by
      apply Classical.byContradiction; intro n
      simp [selectedCount,hit,sa,n,cs] at many
    rw [pair_comm F a b]
    exact pair_safe d.sys ((pair_comm F a b) ▸ t.source) (Ne.symm ab) sb
  exact ⟨cs,t.lower,t.missing,t.labelM,recH,guardH,fun _ mz nz => recH.pays d.sys.good d.sys.cap mz nz⟩

theorem Guard.positive (u : Guard F S M a b c) : 1 ≤ (gap S M (face F M a b)).length :=
  List.length_pos_iff_exists_mem.mpr ⟨c,gapped.mpr ⟨u.selected,u.inside,u.missing⟩⟩

theorem Guard.tight_two (u : Guard (real L) S M a b c)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (q : TriplePlan (real L) S g M 3 a b c)
    (two : selectedCount S a b c = 2) (tight : (ext S M).length = 3)
    (small : (gap S M (face (real L) M a b)).length < 3)
    (hz : z ∈ ext S M) : dest L (face (real L) M a b) z = top := by
  by_cases sa : a ∈ S
  · have sb : b ∉ S := by
      intro h
      simp [selectedCount,hit,sa,h,u.selected] at two
    exact tight_top rows weak s p lines (q.payB.send sb) q.payC.dir.hb tight small hz
  · exact tight_top rows weak s p lines (q.payA.send sa) q.payC.dir.ha tight small hz

theorem TriplePlan.rotate (q : TriplePlan F S g M r a b c) (d : GapRow F M r) :
    TriplePlan F S g M r b c a := by
  have b' := q.best.rotate d
  exact ⟨b',b'.nd d,b'.distinct_faces d,fun _ l => b'.no_line d l,q.payA,q.payB,q.payC⟩

/-- Actual rank-six interface. The optimal triple, its canonical
directions, the small-q exterior bound and the protected recovery units
at every selected direction are conclusions. -/
theorem actual_six_plan (rows : Rows L 6) (weak : Weak L) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3) (mm : M ∈ L)
    (dk : Depth (real L) (core (real L) M) 3)
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g) :
    Depth (real L) M 6 ∧ 3 ≤ (ext S M).length ∧ (∀ z ∈ ext S M, dest L M z = top) ∧
    ∃ a b c, TriplePlan (real L) S g M 3 a b c ∧
      (selectedCount S a b c ≤ 1 → 5 ≤ (ext S M).length) ∧
      (2 ≤ selectedCount S a b c →
        (c ∈ S → Guard (real L) S M a b c) ∧
        (a ∈ S → Guard (real L) S M b c a) ∧
        (b ∈ S → Guard (real L) S M c a b)) := by
  have s := of_rows rows bottom atoms pc
  have d : GapRow (real L) M 3 := ⟨s,mm,by decide,dk,rows.height M⟩
  obtain ⟨a,b,c,q⟩ := d.plan p lines
  refine ⟨d.depth,three_exterior rows weak s p mm,
    fun _ hz => own_top rows d.depth (exterior.mp hz).2,
    a,b,c,q,q.exterior_five s p lines,?_⟩
  intro many
  refine ⟨q.best.guard d many,(q.best.rotate d).guard d ?_,((q.best.rotate d).rotate d).guard d ?_⟩
  all_goals unfold selectedCount at many ⊢; omega

#check tight_top
#check Guard.tight_two
#check actual_six_plan
#print axioms own_top
#print axioms tight_top
#print axioms pair_safe
#print axioms Best.guard
#print axioms Guard.tight_two
#print axioms actual_six_plan
end
end H7Three
