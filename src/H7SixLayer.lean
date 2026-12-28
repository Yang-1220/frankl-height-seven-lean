import H7SixGeometry

/-! Passing from genuine ordered strategies to the elementary local
layer interface. The reduced rank is a lower bound on the true rank. -/
namespace H7SixCore
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo H7Three
open H7Branches H7Ordered H7OrderedBasis H7Line Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)}
variable {D E M R W V U B : Region α} {A X S G J Y : List α}
variable {a b c x y z : α} {k d : Nat} {s : Schedule α}
set_option maxHeartbeats 1100000
set_option maxRecDepth 16384


structure Shape (A X : List α) (H : List (Region α)) (d : Nat) : Prop where
  na : A.Nodup
  la : A.length = 6
  nx : X.Nodup
  lx : X.length = 3
  dis : ∀ t ∈ A, t ∉ X
  nd : H.Nodup
  meet : ∀ W ∈ H, ∀ V ∈ H, proj W V ∈ H
  inside : ∀ W ∈ H, Incl W (retain A X)
  width : ∀ W ∈ H, num A W ≤ 3 ∨ num A W = 6
  full : ∀ W ∈ H, num X W = 3 → num A W = 6
  rank : ∀ W ∈ H, low (num A W) + num X W + d ≤ 6
  overlap : ∀ W ∈ H, ∀ V ∈ H, num A W < 6 → num A V < 6 →
    2 ≤ num A (proj W V) → ∀ z ∈ A, W z ↔ V z

structure Single (A X : List α) (H : List (Region α)) : Prop where
  empty : zero ∈ H
  least : ∀ W ∈ H, ∀ x, W x → ∃ V ∈ H, V x ∧
    low (num A V) + num X V ≤ 2 ∧ ∀ D ∈ H, D x → Incl V D

def Double (A X : List α) (H : List (Region α)) :=
  ∃ V ∈ H, num A V + num X V ≤ 1 ∧ ∀ D ∈ H, Incl V D

structure Exact (F : Region α → Prop) (s : Schedule α) (A X : List α)
    (J : List α) (H : List (Region α)) : Prop where
  nd : H.Nodup
  existsRow : H ≠ []
  members : ∀ W, W ∈ H ↔ Active F s (retain A X) W (labels J)
  toggles : J.Nodup

theorem original_labels (p : Active F s (retain A X) W (labels J)) (hc : ClosedWhenGood F) :
    ∀ x, retain A X x → (cl F W x ↔ W x) := by
  obtain ⟨st⟩ := p
  have eq := (st.branches.base hc).2
  intro x h
  exact ⟨fun hx => eq ▸ (show proj (retain A X) (cl F W) x from ⟨h,hx⟩),extensive F _ x⟩

theorem Frame.active_rank (f : Frame F M A X)
    (p : Active F s (retain A X) W (labels J)) :
    Depth F (cl F W) (low (num A W) + num X W) := by
  have v := original_labels p f.sys.good
  obtain ⟨st⟩ := p
  have rank := f.rank (st.branches.base f.sys.good).1
  rw [num_eq (A:=A) (fun z h => v z (Or.inl h)),num_eq (A:=X)
    (fun z h => v z (Or.inr h))] at rank
  exact rank

theorem Exact.shape (e : Exact F s A X J H) (f : Frame F M A X) :
    Shape A X H J.length := by
  have live := fun W => (e.members W).mp
  have old := fun W m => original_labels (live W m) f.sys.good
  have coreN (W) (m : W ∈ H) : num A (cl F W) = num A W := num_eq (fun z h => old W m z (Or.inl h))
  have genN (W) (m : W ∈ H) : num X (cl F W) = num X W := num_eq (fun z h => old W m z (Or.inr h))
  have realW (W) (m : W ∈ H) := (Classical.choice (live W m)).branches.base f.sys.good
  refine ⟨f.na,f.la,f.nx,f.lx,f.disjoint,e.nd,
    fun W m V n => (e.members _).mpr (active_meet f.meet (live W m) (live V n)),
    fun W m => (Classical.choice (live W m)).branches.leaves,?_,?_,?_,?_⟩
  · intro W m
    rw [← coreN W m]
    exact f.width (realW W m).1
  · intro W m h
    rw [← coreN W m]
    exact f.full (realW W m).1 ((genN W m).trans h)
  · intro W m
    exact (Classical.choice (live W m)).branches.rank f.sys.good f.sys.cap e.toggles
      (f.active_rank (live W m))
  · intro W m V n smallW smallV many z h
    have sub : num A (proj W V) ≤ num A (proj (cl F W) (cl F V)) :=
      num_mono f.na (fun t _ v => ⟨extensive F _ t v.1,extensive F _ t v.2⟩)
    rw [← coreN W m] at smallW
    rw [← coreN V n] at smallV
    exact (old W m z (Or.inl h)).symm.trans
      ((f.overlap (realW W m).1 (realW V n).1 smallW smallV
        (Nat.le_trans many sub) z h).trans (old V n z (Or.inl h)))

theorem Exact.cap_at_pair (e : Exact F s A X J H) (f : Frame F M A X)
    (m : W ∈ H) (xy : x ≠ y) (fp : F (pair F x y))
    (w : Incl W (pair F x y)) (on : ∀ t ∈ J, pair F x y t) :
    low (num A W) + num X W + J.length ≤ 3 := by
  have live := (e.members W).mp m
  obtain ⟨r,i⟩ := depth_grow f.sys.good (f.active_rank live) fp
    ((cl_le_iff _ fp).mpr w) on (Classical.choice live).branches.off.lift e.toggles
  exact f.sys.pc _ _ xy fp _ (lift_rank r fp i)

theorem Exact.single (e : Exact F s A X [x] H) (f : Frame F M A X) : Single A X H := by
  constructor
  · obtain ⟨W,m⟩ := List.exists_mem_of_ne_nil H e.existsRow
    have live := (e.members _).mp m
    have st := Classical.choice live
    have outside : ¬ retain A X x := by
      intro h
      have w : W x := st.trace ones ▸ (show proj (retain A X) (st.run ones) x from
        ⟨h,(st.bit ones x (by simp [labels])).mpr trivial⟩)
      exact st.branches.off.out (by simp : x ∈ [x]) w
    apply (e.members _).mpr
    apply empty_single f.sys.bottom (f.sys.atoms x) (by simp [labels])
      (st.inside _ (by simp [labels]))
    · intro t mem h
      exact outside ((show t=x by simpa [labels] using h) ▸ mem)
    · intro t _ h
      rw [show t=x by simpa [labels] using h]
      exact Nat.le_refl _
  · intro W m y wy
    have live := (e.members _).mp m
    have st := Classical.choice live
    have sub : Incl (labels [y]) W := fun t h => (show t=y by simpa [labels] using h).symm ▸ wy
    obtain ⟨act,inc,least⟩ := least_trace f.sys.good f.meet live sub
    have eq : anchor F (labels [y]) (labels [x]) = pair F y x := by
      unfold anchor pair; congr 1; funext t; simp [labels]
    rw [eq] at act inc least
    have mem := (e.members _).mpr act
    have ne : y ≠ x := fun h => st.branches.off.out (by simp : x ∈ [x]) (h ▸ wy)
    have fd := pair_closed f.sys.good (st.real ones) (st.contains ones y wy)
      ((st.bit ones x (by simp [labels])).mpr trivial)
    have hi := e.cap_at_pair f mem ne fd (fun _ h => h.2)
      (fun t m => (List.mem_singleton.mp m).symm ▸ H7Exchange.right F y x)
    simp only [List.length_cons,List.length_nil] at hi
    exact ⟨_,mem,inc y (by simp [labels]),by omega,
      fun V v vy => least V ((e.members _).mp v)
        (fun t h => (show t=y by simpa [labels] using h).symm ▸ vy)⟩

theorem Exact.double (e : Exact F s A X [x,y] H) (f : Frame F M A X) : Double A X H := by
  obtain ⟨W,m⟩ := List.exists_mem_of_ne_nil H e.existsRow
  have live := (e.members _).mp m
  have st := Classical.choice live
  obtain ⟨act,_,least⟩ := least_trace f.sys.good f.meet live
    (show Incl zero W from fun _ h => False.elim h)
  have eq : anchor F zero (labels [x,y]) = pair F x y := by
    unfold anchor pair; congr 1; funext t; simp [zero]
  rw [eq] at act least
  have mem := (e.members _).mpr act
  have ne : x ≠ y := fun h => (List.nodup_cons.mp e.toggles).1 (by simp [h])
  have fd := pair_closed f.sys.good (st.real ones)
    ((st.bit ones x (by simp [labels])).mpr trivial) ((st.bit ones y (by simp [labels])).mpr trivial)
  have hi := e.cap_at_pair f mem ne fd (fun _ h => h.2)
    (fun t m => extensive F (labels [x,y]) t m)
  simp only [List.length_cons,List.length_nil,low] at hi
  refine ⟨_,mem,?_,fun V v => least V ((e.members _).mp v) (fun _ h => False.elim h)⟩
  split at hi <;> omega

theorem Exact.basics (e : Exact F s A X [] H) (f : Frame F M A X) :
    zero ∈ H ∧ ∀ a ∈ A, labels [a] ∈ H := by
  have eq : labels ([] : List α) = (zero : Region α) := by funext t; simp [labels,zero]
  have ok (W : Region α) (fd : F W) (sub : Incl W (retain A X)) : W ∈ H := by
    apply (e.members _).mpr
    rw [eq]
    apply empty_index.mpr
    exact ⟨W,fd,incl_antisymm (fun _ h => h.2) (fun _ h => ⟨sub _ h,h⟩)⟩
  exact ⟨ok _ f.sys.bottom (fun _ h => False.elim h),
    fun a m => ok _ (f.sys.atoms a) (fun _ h => Or.inl ((show _ = a by simpa [labels] using h).symm ▸ m))⟩

set_option pp.fullNames true
#print axioms Exact.shape
#print axioms Exact.single
#print axioms Exact.double
#print axioms Exact.basics
end
end H7SixCore

