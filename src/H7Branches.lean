import H7RankCap

/-! R08. A finite segment of the universal/exists tree already forces the
rank drop. We require actual closed rows witnessing the all-on pattern and
each single omitted universal label. Existential labels need not be listed.
No upper bound on ambient size; no matroid or exchange assumption. -/
namespace H7Branches
open FranklGenerators H7Exchange H7RankCap Classical
universe u
variable {α : Type u} {F : Region α → Prop}
variable {S W A B T : Region α} {J : List α} {r : Nat}

def proj (S D : Region α) : Region α := fun x => S x ∧ D x

def OffRows (F : Region α → Prop) (W : Region α) (J : List α) : Prop :=
  ∀ x ∈ J, ∃ N, F N ∧ Incl W N ∧ ¬ N x ∧ ∀ y ∈ J, y ≠ x → N y

structure Branches (F : Region α → Prop) (S W : Region α) (J : List α) : Prop where
  allOn : ∃ T, F T ∧ proj S T = W ∧ ∀ x ∈ J, T x
  off : OffRows F W J

theorem OffRows.lift (o : OffRows F W J) : OffRows F (cl F W) J := by
  intro x hx
  obtain ⟨N,fn,wn,nx,rest⟩ := o x hx
  exact ⟨N,fn,(cl_le_iff F fn).mpr wn,nx,rest⟩

theorem OffRows.weaken (o : OffRows F W J) {K : List α} (sub : ∀ x ∈ K, x ∈ J) :
    OffRows F W K := by
  intro x hx
  obtain ⟨N,fn,wn,nx,rest⟩ := o x (sub x hx)
  exact ⟨N,fn,wn,nx,fun y hy => rest y (sub y hy)⟩

theorem OffRows.out (o : OffRows F A J) {x : α} (hx : x ∈ J) : ¬ A x := by
  obtain ⟨_,_,i,h,_⟩ := o x hx
  exact fun a => h (i x a)

theorem OffRows.tail {x : α} (o : OffRows F A (x :: J)) (fresh : x ∉ J) :
    OffRows F (step F A x) J := by
  intro y hy
  obtain ⟨N,fn,an,ny,other⟩ := o y (List.mem_cons_of_mem _ hy)
  have xy : x ≠ y := fun e => fresh (e.symm ▸ hy)
  exact ⟨N,fn,step_le fn an (other x (by simp) xy),ny,
    fun z hz => other z (List.mem_cons_of_mem _ hz)⟩

/-- Every prefix in any permutation of these witnesses is strict. In
particular the length bound is not an assumption of minimal generation. -/
theorem depth_grow (hc : ClosedWhenGood F) (d : Depth F A r) (ft : F T)
    (at' : Incl A T) (on : ∀ x ∈ J, T x) (o : OffRows F A J) (nd : J.Nodup) :
    Depth F (grow F A J) (r + J.length) ∧ Incl (grow F A J) T := by
  induction J generalizing A r with
  | nil => exact ⟨d,at'⟩
  | cons x J ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have tx := on x (by simp)
    have fx := step_closed hc ft at' tx
    have e : A ≠ step F A x := fun he => o.out (by simp : x ∈ x :: J)
      (he.symm ▸ added F A x)
    have h := ih (Depth.next d fx ⟨step_incl F A x,e⟩) (step_le ft at' tx)
      (fun y hy => on y (List.mem_cons_of_mem _ hy)) (o.tail fresh) nd'
    have ar : r + (x :: J).length = r + 1 + J.length := by simp; omega
    rw [ar]
    exact h

theorem Branches.leaves (b : Branches F S W J) : Incl W S := by
  obtain ⟨T,_,e,_⟩ := b.allOn
  rw [← e]
  exact fun _ h => h.1

theorem Branches.base (b : Branches F S W J) (hc : ClosedWhenGood F) :
    F (cl F W) ∧ proj S (cl F W) = W := by
  obtain ⟨T,ft,e,_⟩ := b.allOn
  have wt : Incl W T := by rw [← e]; exact fun _ h => h.2
  refine ⟨hc _ ⟨T,ft,wt⟩, incl_antisymm ?_ ?_⟩
  · intro x hx
    exact e ▸ (show proj S T x from ⟨hx.1,(cl_le_iff F ft).mpr wt _ hx.2⟩)
  · exact fun x hx => ⟨b.leaves x hx,extensive F W x hx⟩

theorem Branches.rank (b : Branches F S W J) (hc : ClosedWhenGood F)
    (cap : Cap F 6) (nd : J.Nodup) (d : Depth F (cl F W) r) : r + J.length ≤ 6 := by
  obtain ⟨T,ft,e,on⟩ := b.allOn
  have wt : Incl W T := by rw [← e]; exact fun _ h => h.2
  exact cap _ _ (depth_grow hc d ft ((cl_le_iff F ft).mpr wt) on b.off.lift nd).1

/-- If a double system contains the full trace, every other row starts at
rank at most three. The extra strict step is taken *before* its two toggles. -/
theorem below_full (hc : ClosedWhenGood F) (cap : Cap F 6)
    (nd : J.Nodup) (two : 2 ≤ J.length) (full : Branches F S S J)
    (b : Branches F S W J) (ne : W ≠ S) (d : Depth F (cl F W) r) : r ≤ 3 := by
  obtain ⟨fs,es⟩ := full.base hc
  have i := (cl_le_iff F fs).mpr (incl_trans b.leaves (extensive F S))
  have e : cl F W ≠ cl F S := by
    intro eq
    exact ne ((b.base hc).2.symm.trans ((congrArg (proj S) eq).trans es))
  have := full.rank hc cap nd (Depth.next d fs ⟨i,e⟩)
  omega

#check depth_grow
#check below_full
#print axioms depth_grow
#print axioms Branches.base
#print axioms Branches.rank
#print axioms below_full
end H7Branches
