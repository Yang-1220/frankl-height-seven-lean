import H7SixLayer

/-! One pair of independent directions: an incidence bound in the six
core labels, including every forced negative intersection. -/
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

variable {β : Type u} {I : List β} {g h : β → Int} {b₀ : β} {m n : Int}

theorem mass_le (e : ∀ x ∈ I, g x ≤ h x) : mass I g ≤ mass I h := by
  have := mass_nn (X:=I) (f:=fun x => h x - g x) (fun x m => Int.sub_nonneg.mpr (e x m))
  rw [mass_sub] at this
  omega

theorem mass_times (I : List β) (m : Int) (g : β → Int) :
    mass I (fun x => m * g x) = m * mass I g := by
  induction I with
  | nil => simp [mass]
  | cons x I ih => rw [mass_cons,mass_cons,ih,Int.mul_add]

theorem mass_const (I : List β) (n : Int) : mass I (fun _ => n) = n * I.length := by
  induction I with
  | nil => simp [mass]
  | cons x I ih => rw [mass_cons,ih]; simp only [List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.mul_add,Int.mul_one]; omega

theorem point_bound (e : ∀ x ∈ I, g x ≤ n) : mass I g ≤ n * I.length := by
  have q := mass_le (h:=fun _ => n) e
  rw [mass_const] at q
  exact q

theorem one_bound (nd : I.Nodup) (bp : 0 ≤ n)
    (val : ∀ x ∈ I, g x ≤ n)
    (inj : ∀ x ∈ I, ∀ y ∈ I, 0 < g x → 0 < g y → x = y) : mass I g ≤ n := by
  by_cases ex : ∃ x ∈ I, 0 < g x
  · obtain ⟨x,m,v⟩ := ex
    have le : mass I g ≤ mass I (fun z => if z = x then n else 0) := by
      apply mass_le
      intro y hy
      split
      · exact val y hy
      next ne => exact Int.le_of_not_gt (fun h => ne (inj _ hy _ m h v))
    rw [spike nd,ite_eq_left m] at le
    exact le
  have hi := point_bound (g:=g) (I:=I) (n:=0) (fun z u =>
    Int.le_of_not_gt (fun h => ex ⟨z,u,h⟩))
  omega

theorem at_least (nd : I.Nodup) (m : b₀ ∈ I) (nn : ∀ x ∈ I, 0 ≤ g x) :
    g b₀ ≤ mass I g := by
  have le : mass I (fun z => if z = b₀ then g b₀ else 0) ≤ mass I g := by
    apply mass_le
    intro z h
    split
    next e => rw [e]; exact Int.le_refl _
    · exact nn z h
  rw [spike nd,ite_eq_left m] at le
  exact le

def unitI (P : Prop) : Int := if P then 1 else 0

theorem unit_range (P : Prop) : 0 ≤ unitI P ∧ unitI P ≤ 1 := by
  unfold unitI; split <;> omega

theorem unit_pos {P : Prop} : 0 < unitI P ↔ P := by
  unfold unitI; split <;> simp_all

theorem num_mass (A : List α) (D : Region α) :
    mass A (fun a => unitI (D a)) = (num A D : Int) := by
  unfold unitI
  rw [tally]
  simp only [Int.one_mul]; rfl

theorem num_pos (m : a ∈ A) (w : W a) : 0 < num A W :=
  List.length_pos_iff_exists_mem.mpr ⟨a,picked.mpr ⟨m,w⟩⟩

theorem num_get (h : 0 < num A W) : ∃ a ∈ A, W a := by
  obtain ⟨a,m⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (pick A W).length from h)
  exact ⟨a,picked.mp m⟩

theorem num_single (na : A.Nodup) (m : a ∈ A) : num A (labels [a]) = 1 := by
  have q := num_mass A (labels [a])
  simp only [unitI,labels,List.mem_singleton] at q
  rw [spike na,ite_eq_left m] at q
  omega

structure Blocks (A : List α) (K : List (Region α)) : Prop where
  na : A.Nodup
  la : A.length = 6
  nd : K.Nodup
  meet : ∀ W ∈ K, ∀ V ∈ K, proj W V ∈ K
  width : ∀ W ∈ K, num A W ≤ 3
  cross : ∀ W ∈ K, ∀ V ∈ K, W ≠ V → num A (proj W V) ≤ 1

def lines (A : List α) (j : Nat) (W : Region α) := unitI (num A W = j)
def degree (A : List α) (j : Nat) (a : α) (W : Region α) := if W a then lines A j W else 0
def loads (A : List α) (a : α) (W : Region α) :=
  2 * degree A 3 a W + degree A 2 a W

theorem degree_nn (A : List α) (k : Nat) (a : α) (W : Region α) :
    0 ≤ degree A k a W ∧ degree A k a W ≤ 1 := by
  unfold degree lines; split
  · exact unit_range _
  · omega

theorem local_cross (k : Blocks A K) (ma : a ∈ A) (mb : b ∈ A)
    (ab : b ≠ a) : mass K (fun W => unitI (W a ∧ W b)) ≤ 1 := by
  refine one_bound k.nd (by omega) (fun _ _ => (unit_range _).2) ?_
  intro W m V n w v
  obtain ⟨wa,wb⟩ := unit_pos.mp w
  obtain ⟨va,vb⟩ := unit_pos.mp v
  exact Classical.byContradiction (fun ne => Nat.not_succ_le_self 1 (Nat.le_trans
    (num_pair ma mb (Ne.symm ab) (W:=proj W V) ⟨wa,va⟩ ⟨wb,vb⟩) (k.cross W m V n ne)))

theorem row_load (k : Blocks A K) (ma : a ∈ A) (m : W ∈ K) :
    loads A a W = mass A (fun b => unitI (W a ∧ W b ∧ b ≠ a)) := by
  by_cases wa : W a
  · have q : mass A (fun b => unitI (W a ∧ W b ∧ b ≠ a)) =
        mass A (fun b => unitI (W b) - if b=a then 1 else 0) := by
      apply mass_eq
      intro b _
      by_cases h : b=a
      · subst b; simp [wa,unitI]
      · simp [wa,h,unitI]
    rw [q,mass_sub,spike k.na,ite_eq_left ma,num_mass]
    have := num_pos ma wa
    have := k.width _ m
    simp only [loads,degree,lines,wa,ite_true,unitI]
    split <;> split <;> omega
  · simp [loads,degree,unitI,wa,mass_zero]

theorem load_cap (k : Blocks A K) (ma : a ∈ A) : mass K (loads A a) ≤ 5 := by
  rw [mass_eq (g:=fun W => mass A (fun b => unitI (W a ∧ W b ∧ b ≠ a))) (fun _ m => row_load k ma m),
    swap K A (fun W b => unitI (W a ∧ W b ∧ b ≠ a))]
  have lo : mass A (fun b => mass K (fun W => unitI (W a ∧ W b ∧ b ≠ a))) ≤
      mass A (fun b => 1 - if b = a then 1 else 0) := by
    apply mass_le
    intro b mb
    by_cases eq : b=a
    · simp [eq,unitI,mass_zero]
    · have v := local_cross k ma mb eq
      simpa [eq] using v
  rw [mass_sub,spike k.na,ite_eq_left ma,mass_const,k.la] at lo
  omega

theorem incidence_bound (k : Blocks A K) (ma : a ∈ A) :
    2 * mass K (degree A 3 a) + mass K (degree A 2 a) ≤ 2 + 3 * mass K (degree A 1 a) ∧
    mass K (degree A 3 a) ≤ 1 + mass K (degree A 1 a) := by
  have cap := load_cap k ma
  unfold loads at cap
  rw [mass_add,mass_times] at cap
  have non (j : Nat) : 0 ≤ mass K (degree A j a) := mass_nn (fun _ _ => (degree_nn _ _ _ _).1)
  by_cases rep : ∃ W ∈ K, W a ∧ num A W = 1
  · obtain ⟨W,m,wa,n⟩ := rep
    have lower := at_least (g:=degree A 1 a) k.nd m (fun _ _ => (degree_nn _ _ _ _).1)
    rw [show degree A 1 a W = 1 by simp [degree,lines,wa,unitI,n]] at lower
    have := non 2
    omega
  · have inj : ∀ W ∈ K, ∀ V ∈ K, W a → V a → W = V := by
      intro W m V n wa va
      apply Classical.byContradiction; intro ne
      have hi := k.cross W m V n ne
      have lo := num_pos (W:=proj W V) ma ⟨wa,va⟩
      exact rep ⟨_,k.meet _ m _ n,⟨wa,va⟩,by omega⟩
    have q : mass K (loads A a) ≤ 2 := by
      apply one_bound k.nd (by omega)
      · intro W _
        unfold loads degree lines unitI
        by_cases wa : W a
        · simp only [wa,ite_true]; split <;> split <;> omega
        · simp [wa]
      · intro W m V n wa va
        exact inj _ m _ n (Classical.byContradiction (fun d => by simp [loads,degree,d] at wa))
          (Classical.byContradiction (fun d => by simp [loads,degree,d] at va))
    unfold loads at q
    rw [mass_add,mass_times] at q
    have := non 1
    have := non 2
    omega

theorem degree_mass (A : List α) (K : List (Region α)) (j : Nat) :
    mass A (fun a => mass K (degree A j a)) = (j:Int) * mass K (lines A j) := by
  rw [swap A K (degree A j),← mass_times]
  apply mass_eq
  intro W _
  by_cases n : num A W = j
  · simp only [degree,lines,unitI,n,ite_true,Int.mul_one]
    exact (num_mass A W).trans (by rw [n])
  · simp [degree,lines,unitI,n,mass_zero]

theorem census (k : Blocks A K) :
    6 * mass K (lines A 3) + 2 * mass K (lines A 2) ≤ 12 + 3 * mass K (lines A 1) ∧
    3 * mass K (lines A 3) ≤ 6 + mass K (lines A 1) := by
  have a := mass_le (I:=A)
    (g:=fun t => 2 * mass K (degree A 3 t) + mass K (degree A 2 t))
    (h:=fun t => 2 + 3 * mass K (degree A 1 t)) (fun _ m => (incidence_bound k m).1)
  have b := mass_le (I:=A)
    (g:=fun t => mass K (degree A 3 t)) (h:=fun t => 1 + mass K (degree A 1 t))
    (fun _ m => (incidence_bound k m).2)
  rw [mass_add,mass_times,degree_mass,degree_mass,mass_add,mass_const,mass_times,
    degree_mass,k.la] at a
  rw [degree_mass,mass_add,mass_const,degree_mass,k.la] at b
  omega

theorem group_cap (k : Blocks A K) :
    mass K (fun W => 9 * (num A W : Int) - 17) ≤ 13 := by
  have nn (j : Nat) : 0 ≤ mass K (lines A j) := mass_nn (fun _ _ => (unit_range _).1)
  obtain ⟨a,b⟩ := census k
  have z := nn 0
  have o := nn 1
  have exception : 0 < mass K (lines A 0) ∨ 0 < mass K (lines A 1) ∨ mass K (lines A 3) ≤ 1 := by
    by_cases e : 0 < mass K (lines A 0)
    · exact Or.inl e
    by_cases r : 0 < mass K (lines A 1)
    · exact Or.inr (Or.inl r)
    refine Or.inr (Or.inr (one_bound k.nd (by omega) (fun _ _ => (unit_range _).2) ?_))
    intro W m V n _ _
    apply Classical.byContradiction; intro diff
    have small := k.cross W m V n diff
    have q := k.meet W m V n
    have zc := at_least (g:=lines A 0) k.nd q (fun _ _ => (unit_range _).1)
    have oc := at_least (g:=lines A 1) k.nd q (fun _ _ => (unit_range _).1)
    unfold lines unitI at zc oc e r
    split at zc <;> split at oc <;> omega
  have eq : mass K (fun W => 9 * (num A W : Int) - 17) =
      mass K (fun W => 10 * lines A 3 W + lines A 2 W -
        8 * lines A 1 W - 17 * lines A 0 W) := by
    apply mass_eq
    intro W m
    have := k.width W m
    simp only [lines,unitI]
    split <;> split <;> split <;> split <;> omega
  rw [eq,mass_sub,mass_sub,mass_add,mass_times,mass_times,mass_times]
  omega

set_option pp.fullNames true
#print axioms incidence_bound
#print axioms census
#print axioms group_cap

end
end H7SixCore

