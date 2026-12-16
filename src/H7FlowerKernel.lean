import H7PetalKernel
import H7FourBase

/-! Intrinsic rank-three center from genuine blocked minimum pairs.
This module does not assume terminality of either minimum label, or a
preassigned center for equal flowers. -/
namespace H7FlowerKernel
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7FourBase Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A M R T U V D N : Region α} {L : List (Region α)}
variable {p a i j b t : α}

/-- This is the residual configuration after direct and internal choices.
The normalized rank-three bound may instead be obtained from no internal
rank-four pair-vertex containing R in the next module. -/
structure Seed (F : Region α → Prop) (A M R : Region α) (p a i j : α) : Prop where
  source : A = pair F p a
  depth : Depth F A 4
  target : F M
  minimum : Minimum F A M [i,j]
  row : R = pair F i j
  hit : R a
  term : Terminal F a
  thin : ¬ Depth F R 4
  block : Blocked F A M p a

theorem rank2_max (thin : ¬ Depth F R 4) (fr : F R) (d : Depth F T 2)
    (fu : F U) (tu : Incl T U) (ur : Proper U R) : T = U :=
  Classical.byContradiction (fun ne => thin
    (Depth.next (Depth.next d fu ⟨tu,ne⟩) fr ur))

theorem rank3_max (thin : ¬ Depth F R 4) (fr : F R) (d : Depth F T 3)
    (tr : Incl T R) : T = R :=
  Classical.byContradiction (fun ne => thin (Depth.next d fr ⟨tr,ne⟩))

theorem Seed.lower (b : Seed F A M R p a i j) :
    Incl A M ∧ M i ∧ M j ∧ Incl R M := by
  have h := (grow_le_iff F b.target A [i,j]).mp
    (show Incl (grow F A [i,j]) M by rw [b.minimum.1]; exact incl_refl _)
  have mi := h i (Or.inr (by simp))
  have mj := h j (Or.inr (by simp))
  exact ⟨fun x v => h _ (Or.inl v),mi,mj,b.row.symm ▸ pair_le b.target mi mj⟩

theorem Seed.ax (b : Seed F A M R p a i j) : A a := by
  rw [b.source]; exact H7Exchange.right _ _ _

theorem Seed.ap (b : Seed F A M R p a i j) : A p := by
  rw [b.source]; exact H7Exchange.left _ _ _

theorem Seed.ri (b : Seed F A M R p a i j) : R i := by
  rw [b.row]; exact H7Exchange.left _ _ _

theorem Seed.rj (b : Seed F A M R p a i j) : R j := by
  rw [b.row]; exact H7Exchange.right _ _ _

theorem Seed.real (b : Seed F A M R p a i j) (hc : ClosedWhenGood F) : F R := by
  rw [b.row]
  exact pair_closed hc b.target b.lower.2.1 b.lower.2.2.1

theorem Seed.lift (b : Seed F A M R p a i j) (fd : F D) (ad : Incl A D)
    (rd : Incl R D) : Incl M D := by
  rw [← b.minimum.1]
  apply (grow_le_iff F fd _ _).mpr
  intro z hz
  rcases hz with h|h
  · exact ad _ h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact rd _ b.ri
    · exact rd _ b.rj

theorem Seed.opp (b : Seed F A M R p a i j) (hc : ClosedWhenGood F) : ¬ R p := by
  intro rp
  have low : Incl A R := by rw [b.source]; exact pair_le (b.real hc) rp b.hit
  exact b.thin (climb b.depth (b.real hc) low)

/-- Any proper pair line of depth at least two in the flower contains a.
Otherwise it forces the target over A but avoids both representatives. -/
theorem Seed.center (b : Seed F A M R p a i j) (hc : ClosedWhenGood F)
    {u v : α} (dep : Depth F (pair F u v) 2) (sub : Incl (pair F u v) R) :
    pair F u v a := by
  apply Classical.byContradiction
  intro out
  have rm := b.lower.2.2.2
  have am := b.lower.1
  have um := rm u (sub _ (H7Exchange.left _ _ _))
  have vm := rm v (sub _ (H7Exchange.right _ _ _))
  let J := step F (pair F u v) a
  have fj := step_closed hc (b.real hc) sub b.hit
  have d3 : Depth F J 3 := Depth.next dep fj
    ⟨step_incl F _ _,fun e => out (e.symm ▸ added _ _ _)⟩
  have eq : J = R := rank3_max b.thin (b.real hc) d3 (step_le (b.real hc) sub b.hit)
  have low : Incl (grow F A [u,v]) M := by
    apply (grow_le_iff F b.target _ _).mpr
    intro z hz
    rcases hz with h|h
    · exact am _ h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact um
      · exact vm
  have fd := grow_closed F hc (depth_closed F b.depth) b.target [u,v] low
  have incl := (grow_le_iff F fd A [u,v]).mp (incl_refl _)
  have ad := grow_incl F A [u,v]
  have td := pair_le fd (incl u (Or.inr (by simp))) (incl v (Or.inr (by simp)))
  have rd : Incl R (grow F A [u,v]) := by
    rw [← eq]
    exact step_le fd td (ad _ b.ax)
  have m := two_min (debt_of_minimum b.target b.minimum (by simp))
    (p:=u) (t:=v) (incl_antisymm low (b.lift fd ad rd))
  exact (b.block u v m).elim (fun h => b.opp hc (sub _ h)) out

theorem Seed.outside (b : Seed F A M R p a i j) (hc : ClosedWhenGood F) :
    ¬ A i ∧ ¬ A j := by
  have q := minimum_outside F hc (depth_closed F b.depth) b.target b.minimum
  exact ⟨q i (by simp),q j (by simp)⟩

theorem Seed.petal (b : Seed F A M R p a i j) (f : Family F L)
    (bot : F zero) (rt : R t) (ne : a ≠ t) :
    Depth F (pair F a t) 2 ∧ Proper (pair F a t) R := by
  have hc := (counts f bot).good
  have tr := pair_le (b.real hc) b.hit rt
  refine ⟨petal_depth f bot b.term ne, tr,?_⟩
  intro eq
  have debt := debt_of_minimum b.target b.minimum (by simp)
  have mt := b.lower.2.2.2 _ rt
  have fd := step_closed hc b.target b.lower.1 mt
  have ad := step_incl F A t
  have rd : Incl R (step F A t) := by
    rw [← eq]
    exact pair_le fd (ad _ b.ax) (added _ _ _)
  exact debt.not_one t mt (incl_antisymm (step_le b.target b.lower.1 mt) (b.lift fd ad rd))

theorem Seed.r3 (b : Seed F A M R p a i j) (f : Family F L)
    (bot : F zero) : Depth F R 3 := by
  have hc := (counts f bot).good
  have ai : a ≠ i := fun e => (b.outside hc).1 (e ▸ b.ax)
  obtain ⟨dep,lt⟩ := b.petal f bot b.ri ai
  exact Depth.next dep (b.real hc) lt

theorem Seed.intersection (b : Seed F A M R p a i j) (f : Family F L)
    (bot : F zero) (at' : A t) (rt : R t) : t = a := by
  apply Classical.byContradiction
  intro ne
  have hc := (counts f bot).good
  have fr := b.real hc
  have mt := b.lower.2.1
  have fd := step_closed hc b.target b.lower.1 mt
  have debt := debt_of_minimum b.target b.minimum (by simp)
  have ax := step_incl F A i
  have miss : ¬ Incl R (step F A i) := fun sub =>
    debt.not_one i mt (incl_antisymm (step_le b.target b.lower.1 mt) (b.lift fd ax sub))
  have fi := f.meets _ _ fd fr
  have low : Proper (proj (step F A i) R) R :=
    ⟨fun _ x => x.2,fun eq => miss (fun z hz =>
      (show proj (step F A i) R z from eq.symm ▸ hz).1)⟩
  have d := petal_depth f bot b.term (Ne.symm ne)
  have sub : Incl (pair F a t) (proj (step F A i) R) :=
    pair_le fi ⟨ax _ b.ax,b.hit⟩ ⟨ax _ at',rt⟩
  have eq := rank2_max b.thin fr d fi sub low
  have ii : proj (step F A i) R i := ⟨added _ _ _,b.ri⟩
  exact (b.outside hc).1 (pair_le (depth_closed F b.depth) b.ax at' i (eq.symm ▸ ii))

def Intrinsic (F : Region α → Prop) (R : Region α) (a : α) :=
  R a ∧ ∀ u v, Depth F (pair F u v) 2 → Incl (pair F u v) R → pair F u v a

theorem Seed.intrinsic (b : Seed F A M R p a i j) (hc : ClosedWhenGood F) :
    Intrinsic F R a := ⟨b.hit,fun _ _ dep sub => b.center hc dep sub⟩

theorem Seed.unique (b : Seed F A M R p a i j) (f : Family F L)
    (bot : F zero) (h : Intrinsic F R t) : t = a := by
  apply Classical.byContradiction
  intro ne
  have hc := (counts f bot).good
  have fr := b.real hc
  have ai : a ≠ i := fun e => (b.outside hc).1 (e ▸ b.ax)
  have aj : a ≠ j := fun e => (b.outside hc).2 (e ▸ b.ax)
  obtain ⟨di,li⟩ := b.petal f bot b.ri ai
  obtain ⟨dj,lj⟩ := b.petal f bot b.rj aj
  obtain ⟨dt,lt⟩ := b.petal f bot h.1 (Ne.symm ne)
  have eqi := rank2_max b.thin fr dt (depth_closed F di)
    (pair_le (depth_closed F di) (H7Exchange.left _ _ _) (h.2 a i di li.1)) li
  have eqj := rank2_max b.thin fr dt (depth_closed F dj)
    (pair_le (depth_closed F dj) (H7Exchange.left _ _ _) (h.2 a j dj lj.1)) lj
  have ri : Incl R (pair F a t) := by
    rw [b.row]
    exact pair_le (depth_closed F dt) (eqi.symm ▸ H7Exchange.right _ _ _)
      (eqj.symm ▸ H7Exchange.right _ _ _)
  exact lt.2 (incl_antisymm lt.1 ri)

theorem low_singleton (f : Family F L) (bot : F zero) (stars : Stars F)
    (small : ¬ Depth F (sing F t) 2) : sing F t = labels [t] := by
  apply incl_antisymm _ (extensive F _)
  intro x h
  by_cases e : x = t
  · simp [labels,e]
  have term := stars t x h e
  have sx := single_self F x
  have d : Depth F (sing F x) 1 :=
    Depth.next (Depth.base bot) (f.singles x)
    ⟨fun _ h => False.elim h,fun eq => (show zero x from eq.symm ▸ sx)⟩
  have ne : sing F x ≠ sing F t := fun eq =>
    e (term x (eq.symm ▸ single_self F t)).symm
  exact False.elim (small (Depth.next d (f.singles t) ⟨force (f.singles _) h,ne⟩))

theorem Seed.singleton (b : Seed F A M R p a i j) (f : Family F L)
    (bot : F zero) (stars : Stars F) (rt : R t) : sing F t = labels [t] := by
  apply low_singleton f bot stars
  intro d
  have hc := (counts f bot).good
  have fr := b.real hc
  by_cases eq : a = t
  · subst t
    have ai : a ≠ i := fun e => (b.outside hc).1 (e ▸ b.ax)
    obtain ⟨di,li⟩ := b.petal f bot b.ri ai
    have z := rank2_max b.thin fr d (depth_closed F di)
      (force (depth_closed F di) (H7Exchange.left _ _ _)) li
    exact (b.outside hc).1 (force (depth_closed F b.depth) b.ax _
      (z.symm ▸ H7Exchange.right F a i))
  · obtain ⟨dt,lt⟩ := b.petal f bot rt eq
    have z := rank2_max b.thin fr d (depth_closed F dt)
      (force (depth_closed F dt) (H7Exchange.right _ _ _)) lt
    exact eq (b.term t (z.symm ▸ H7Exchange.left F a t))

#print axioms Seed.center
#print axioms Seed.r3
#print axioms Seed.intersection
#print axioms Seed.unique
#print axioms Seed.singleton
end
end H7FlowerKernel
