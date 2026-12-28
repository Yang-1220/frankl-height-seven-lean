import H7ThreeTight
import H7OrderedMargins

/-! Six selected labels from a genuine depth-three core and three
independent directions over it. No projection obstruction is assumed. -/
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


def num (A : List α) (W : Region α) := (pick A W).length
def retain (A X : List α) : Region α := fun x => x ∈ A ∨ x ∈ X
def low (n : Nat) := if n = 6 then 3 else min n 2
def val (A X : List α) (W : Region α) : Int :=
  9 * (num A W : Int) + 20 * (num X W : Int) - 57

theorem num_le (A : List α) (W : Region α) : num A W ≤ A.length :=
  List.filter_sublist.length_le

theorem num_eq (h : ∀ z ∈ A, W z ↔ V z) : num A W = num A V := by
  unfold num pick
  rw [List.filter_congr]
  exact fun z m => by simp only [h z m]

theorem num_all (h : ∀ z ∈ A, W z) : num A W = A.length := by
  have eq : pick A W = A := List.filter_eq_self.mpr (by simpa)
  rw [num,eq]

theorem num_mono (nd : A.Nodup) (h : ∀ z ∈ A, W z → V z) : num A W ≤ num A V := by
  have p : (pick A W).Nodup := nd.sublist List.filter_sublist
  exact p.length_le_of_subset (fun z m => picked.mpr ⟨(picked.mp m).1,h z (picked.mp m).1 (picked.mp m).2⟩)

theorem of_max (nd : A.Nodup) (h : A.length ≤ num A W) : ∀ z ∈ A, W z := by
  have p : (pick A W).Nodup := nd.sublist List.filter_sublist
  have all := subset_equal p (show pick A W ⊆ A from fun _ m => (picked.mp m).1) h
  exact fun _ m => (picked.mp (all m)).2

theorem num_zero : num A W = 0 ↔ ∀ z ∈ A, ¬W z := by
  constructor
  · intro h z m w
    have : 0 < (pick A W).length := List.length_pos_iff_exists_mem.mpr ⟨z,picked.mpr ⟨m,w⟩⟩
    exact Nat.ne_of_lt this h.symm
  · intro h
    have e : pick A W = [] := List.eq_nil_iff_forall_not_mem.mpr (fun z m =>
      h z (picked.mp m).1 (picked.mp m).2)
    rw [num,e]; rfl

theorem num_pair (am : a ∈ A) (bm : b ∈ A) (ne : a ≠ b) (wa : W a) (wb : W b) :
    2 ≤ num A W := by
  have p : [a,b] ⊆ pick A W := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact picked.mpr ⟨am,wa⟩
    · exact picked.mpr ⟨bm,wb⟩
  exact (show [a,b].Nodup by simp [ne]).length_le_of_subset p

structure Frame (F : Region α → Prop) (M : Region α) (A X : List α) : Prop where
  sys : System F
  meet : InterClosed F
  fm : F M
  depth : Depth F (core F M) 3
  na : A.Nodup
  la : A.length = 6
  nx : X.Nodup
  lx : X.length = 3
  ar : Incl (labels A) (core F M)
  thin : ThinThree F A
  gen : cl F (labels X) = M
  off : OffRows F (core F M) X

theorem min_off (sys : System F) (fm : F M) (fr : F R) (mn : Minimum F R M X) :
    OffRows F R X := by
  intro x hx
  have sub : Incl (grow F R (X.erase x)) M := by
    have e : Incl (grow F R X) M := mn.1 ▸ incl_refl M
    apply (grow_le_iff F fm _ _).mpr
    have j := (grow_le_iff F fm _ _).mp e
    intro z hz
    exact j _ (hz.imp_right List.mem_of_mem_erase)
  have fd := grow_closed F sys.good fr fm _ sub
  have i := (grow_le_iff F fd R (X.erase x)).mp (incl_refl _)
  refine ⟨_,fd,grow_incl _ _ _,?_,fun y hy n => i _ (Or.inr ((List.mem_erase_of_ne n).mpr hy))⟩
  intro bad
  have eq : grow F R (X.erase x) = M := by
    apply incl_antisymm sub
    rw [← mn.1]
    apply (grow_le_iff F fd _ _).mpr
    intro z hz
    rcases hz with zr|zx
    · exact i _ (Or.inl zr)
    · by_cases eq : z=x
      · exact eq.symm ▸ bad
      exact i _ (Or.inr ((List.mem_erase_of_ne eq).mpr zx))
  have j := mn.2 _ eq
  rw [List.length_erase_of_mem hx] at j
  have := List.length_pos_iff_exists_mem.mpr ⟨x,hx⟩
  omega

theorem frame_exists (rows : Rows L 6) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3) (mm : M ∈ L)
    (dk : Depth (real L) (core (real L) M) 3)
    (p : Selection (real L) S) (large : 6 ≤ num S (core (real L) M)) :
    ∃ A X, Frame (real L) M A X := by
  have sys := of_rows rows bottom atoms pc
  let Z := pick S (core (real L) M)
  let A := Z.take 6
  have nz : Z.Nodup := p.nd.sublist List.filter_sublist
  have sub : A ⊆ Z := (List.take_sublist _ _).subset
  have na : A.Nodup := nz.sublist (List.take_sublist _ _)
  have la : A.length = 6 := by
    change 6 ≤ Z.length at large
    exact (List.length_take (l:=Z) (i:=6)).trans (Nat.min_eq_left large)
  have thin : ThinThree (real L) A := by
    intro D hd
    have nd : (pick A D).Nodup := na.sublist List.filter_sublist
    refine Nat.le_trans (nd.length_le_of_subset ?_) (p.thin _ hd)
    intro z m
    exact picked.mpr ⟨(picked.mp (sub (picked.mp m).1)).1,(picked.mp m).2⟩
  obtain ⟨_,a,b,c,_,mn,nd,_⟩ := core_three sys (force_four sys mm dk) dk
  exact ⟨A,[a,b,c],sys,rows.meet,mm,dk,na,la,nd,rfl,fun _ m =>
    (picked.mp (sub m)).2,thin,restore sys.good sys.cap mm (incl_refl _) mn.1,
    min_off sys mm (depth_closed _ dk) mn⟩

variable (f : Frame F M A X)
theorem Frame.disjoint (f : Frame F M A X) (a : α) (m : a ∈ A) : a ∉ X :=
  fun h => f.off.out h (f.ar _ m)

theorem Frame.line (f : Frame F M A X) (fd : F D) (many : 2 ≤ num A D)
    (small : num A D < 6) : Line F (proj D (core F M)) := by
  have fk := depth_closed _ f.depth
  have fe := f.meet _ _ fd fk
  obtain ⟨x,y,m,n,ne⟩ := two_in
    (show (pick A D).Nodup from f.na.sublist List.filter_sublist) many
  have hit (w : α) (h : w ∈ pick A D) : proj D (core F M) w :=
    ⟨(picked.mp h).2, f.ar _ (picked.mp h).1⟩
  refine ⟨fe,two_depth f.sys fe (hit x m) (hit y n) ne,?_⟩
  have proper : Proper (proj D (core F M)) (core F M) := by
    refine ⟨fun _ v => v.2,?_⟩
    intro e
    have eq := num_all (A:=A) (W:=D)
      (fun z v => (show proj D (core F M) z from e.symm ▸ f.ar z v).1)
    exact Nat.ne_of_lt small (eq.trans f.la)
  intro n dep
  have := universal_cap f.sys f.fm (Depth.next dep fk proper)
  omega

theorem Frame.width (f : Frame F M A X) (fd : F D) : num A D ≤ 3 ∨ num A D = 6 := by
  have u := num_le A D
  rw [f.la] at u
  by_cases big : num A D = 6
  · exact Or.inr big
  by_cases few : num A D ≤ 3
  · exact Or.inl few
  have line := f.line fd (by omega) (by omega)
  have e : num A D = num A (proj D (core F M)) :=
    num_eq (fun z m => ⟨fun h => ⟨h,f.ar z m⟩, fun h => h.1⟩)
  exact Or.inl (e.symm ▸ (show num A (proj D (core F M)) ≤ 3 from f.thin _ line))

theorem Frame.overlap (f : Frame F M A X) (fd : F D) (fe : F E)
    (d : num A D < 6) (e : num A E < 6) (many : 2 ≤ num A (proj D E)) :
    ∀ z ∈ A, D z ↔ E z := by
  have da := f.line fd (Nat.le_trans many (num_mono f.na (fun _ _ h => h.1))) d
  have ea := f.line fe (Nat.le_trans many (num_mono f.na (fun _ _ h => h.2))) e
  obtain ⟨x,y,m,n,ne⟩ := two_in
    (show (pick A (proj D E)).Nodup from f.na.sublist List.filter_sublist) many
  have hit (w : α) (h : w ∈ pick A (proj D E)) :
      proj D (core F M) w ∧ proj E (core F M) w :=
    ⟨⟨(picked.mp h).2.1, f.ar _ (picked.mp h).1⟩,⟨(picked.mp h).2.2, f.ar _ (picked.mp h).1⟩⟩
  obtain ⟨dx,ex⟩ := hit x m
  obtain ⟨dy,ey⟩ := hit y n
  intro z h
  exact ⟨fun v => da.force f.sys fe dx dy ne ex.1 ey.1 z ⟨v,f.ar z h⟩,
    fun v => ea.force f.sys fd ex ey ne dx.1 dy.1 z ⟨v,f.ar z h⟩⟩

theorem Frame.lower (f : Frame F M A X) (fd : F D) :
    Depth F (proj D (core F M)) (low (num A D)) := by
  have fe := f.meet _ _ fd (depth_closed _ f.depth)
  unfold low
  split
  next big =>
    have sub : Incl (core F M) (proj D (core F M)) := by
      apply Classical.byContradiction
      intro n
      have ne : proj D (core F M) ≠ core F M := fun h => n (by rw [h]; exact incl_refl _)
      obtain ⟨x,y,m,l,xy⟩ := two_in
        (show (pick A D).Nodup from f.na.sublist List.filter_sublist) (by change 2 ≤ num A D;omega)
      have hit (w : α) (h : w ∈ pick A D) : proj D (core F M) w :=
        ⟨(picked.mp h).2, f.ar _ (picked.mp h).1⟩
      have line : Line F (proj D (core F M)) := by
        refine ⟨fe,two_depth f.sys fe (hit x m) (hit y l) xy,?_⟩
        intro k h
        have := universal_cap f.sys f.fm
          (Depth.next h (depth_closed _ f.depth) ⟨fun _ v => v.2,ne⟩)
        omega
      have lim : num A (proj D (core F M)) ≤ 3 := f.thin _ line
      have e : num A D = num A (proj D (core F M)) :=
        num_eq (fun z m => ⟨fun h => ⟨h,f.ar z m⟩, fun h => h.1⟩)
      omega
    exact lift_rank f.depth fe sub
  next small =>
    by_cases many : 2 ≤ num A D
    · have hi := num_le A D
      rw [f.la] at hi
      rw [Nat.min_eq_right many]
      exact (f.line fd many (by omega)).low
    by_cases pos : num A D = 0
    · rw [pos]; exact Depth.base fe
    obtain ⟨z,m⟩ := List.length_pos_iff_exists_mem.mp (show 0 < num A D by omega)
    have zz : proj D (core F M) z := ⟨(picked.mp m).2,f.ar _ (picked.mp m).1⟩
    rw [show min (num A D) 2 = 1 by omega]
    exact Depth.next (Depth.base f.sys.bottom) fe
      ⟨fun _ h => False.elim h,fun e => (show zero z from e.symm ▸ zz)⟩

theorem Frame.rank (f : Frame F M A X) (fd : F D) :
    Depth F D (low (num A D) + num X D) := by
  have o : OffRows F (proj D (core F M)) (pick X D) := by
    intro x m
    obtain ⟨N,fn,i,h,q⟩ := f.off x (picked.mp m).1
    exact ⟨N,fn,fun _ v => i _ v.2,h,fun y hy => q y (picked.mp hy).1⟩
  obtain ⟨v,sub⟩ := depth_grow f.sys.good (f.lower fd) fd (fun _ v => v.1)
    (fun _ m => (picked.mp m).2) o (f.nx.sublist List.filter_sublist)
  exact lift_rank v fd sub

theorem Frame.full (f : Frame F M A X) (fd : F D) (h : num X D = 3) : num A D = 6 := by
  have all : ∀ z ∈ X, D z := of_max f.nx (by rw [h,f.lx]; exact Nat.le_refl _)
  have md : Incl M D := by rw [← f.gen]; exact (cl_le_iff F fd).mpr all
  exact (num_all (fun z m => md z (f.ar z m).1)).trans f.la

set_option pp.fullNames true
#print axioms frame_exists
#print axioms Frame.rank
#print axioms Frame.width
#print axioms Frame.overlap
#print axioms Frame.full
end
end H7SixCore

