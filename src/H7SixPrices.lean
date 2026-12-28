import H7SixWings

/-! All pointwise prices depend only on the two actual trace counts.
The 7 by 4 table below checks these two counts, not the size of the
ambient label set, number of rows or number of possible layer shapes. -/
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


def normal (n g : Nat) : Int :=
  (if g = 2 ∧ n ≤ 3 then 9 * (n:Int) - 17 else 0) +
  17 * unitI (g = 1 ∧ n = 6) + 37 * unitI (g = 2 ∧ n = 6)

def directed (n g : Nat) : Int :=
  (if g = 2 ∧ n ≤ 3 then 9 * (n:Int) - 17 else 0) +
  17 * unitI (g = 1 ∧ n = 6) - 10 * unitI (g = 1 ∧ 2 ≤ n ∧ n ≤ 3)

def zeroCharge (n g : Nat) : Int :=
  48 * unitI (n = 1 ∧ g = 0) - 57 * unitI (g = 3)
def pairCharge (n g : Nat) : Int :=
  (if n + g ≤ 1 then 57 - 9 * (n:Int) - 20 * (g:Int) else 0) +
  3 * unitI (n = 6 ∧ g = 0)

def useCore (strict : Bool) (n g : Nat) : Prop :=
  (g = 0 ∧ n ≤ 3) ∨ (strict = false ∧ g = 1 ∧ n ≤ 1)
def useGen (n g : Nat) : Prop := g = 1 ∧ n ≤ 1

def singleCharge (strict : Bool) (n g : Nat) : Int :=
  57 * unitI (n = 0 ∧ g = 0) +
  10 * (if useCore strict n g then (n:Int) else 0) +
  (if strict then 28 else 18) * unitI (useGen n g)

theorem normal_eq (A : List α) (x y z : α) (W : Region α) :
    lane A x y z W + lane A y z x W + lane A z x y W =
      normal (num A W) (num [x,y,z] W) := by
  by_cases a : W x <;> by_cases b : W y <;> by_cases c : W z <;>
    simp [lane,plusOne,plusTwo,group,short,solo,duo,unitI,a,b,c,normal,num_three]

theorem directed_eq (A : List α) (x y z : α) (W : Region α) :
    port A x y z W + port A y z x W + port A z x y W =
      directed (num A W) (num [x,y,z] W) := by
  by_cases a : W x <;> by_cases b : W y <;> by_cases c : W z <;>
    simp [port,plusOne,group,short,covers,solo,duo,unitI,a,b,c,directed,num_three]

def valid (n g : Nat) : Prop :=
  let v := 9 * (n:Int) + 20 * (g:Int) - 57
  let i := low n + g
  v + zeroCharge n g ≤ normal n g ∧
  (i ≤ 5 → v + singleCharge false n g ≤ normal n g ∧
    v + singleCharge true n g ≤ normal n g) ∧
  (i ≤ 4 → v + pairCharge n g ≤ directed n g) ∧
  (i ≤ 3 → v ≤ 0)

set_option maxHeartbeats 6000000 in
theorem prices (n g : Nat) (w : n ≤ 3 ∨ n = 6) (q : g ≤ 3)
    (z : g = 3 → n = 6) : valid n g := by
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by omega
  have t : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl|rfl <;>
    simp [valid,low,normal,directed,unitI,zeroCharge,singleCharge,pairCharge,useCore,useGen] at z ⊢

theorem chart (e : Shape A X H d) (m : W ∈ H) : valid (num A W) (num X W) := by
  have g := num_le X W
  rw [e.lx] at g
  exact prices _ _ (e.width W m) g (e.full _ m)

def cntOne (A : List α) (x y z : α) (H : List (Region α)) : Int :=
  unitI (oneOn A x y z H) + unitI (oneOn A y z x H) + unitI (oneOn A z x y H)
def cntTwo (A : List α) (x y z : α) (H : List (Region α)) : Int :=
  unitI (twoOn A x y z H) + unitI (twoOn A y z x H) + unitI (twoOn A z x y H)

theorem count_bounds (A : List α) (x y z : α) (H : List (Region α)) :
    0 ≤ cntOne A x y z H ∧ cntOne A x y z H ≤ 3 ∧
    0 ≤ cntTwo A x y z H ∧ cntTwo A x y z H ≤ 3 := by
  have a := unit_range (oneOn A x y z H)
  have b := unit_range (oneOn A y z x H)
  have c := unit_range (oneOn A z x y H)
  have g := unit_range (twoOn A x y z H)
  have h := unit_range (twoOn A y z x H)
  have i := unit_range (twoOn A z x y H)
  unfold cntOne cntTwo
  omega

theorem compare_normal (e : Shape A [x,y,z] H d)
    (charge : Region α → Int) (bound : ∀ W ∈ H, val A [x,y,z] W + charge W ≤
      normal (num A W) (num [x,y,z] W)) :
    mass H (val A [x,y,z]) + mass H charge ≤
      39 + 17 * cntOne A x y z H + 37 * cntTwo A x y z H := by
  have q := mass_le (I:=H) (g:=fun W => val A [x,y,z] W + charge W)
    (h:=fun W => lane A x y z W + lane A y z x W + lane A z x y W)
    (fun W m => by rw [normal_eq]; exact bound W m)
  rw [mass_add,mass_add,mass_add] at q
  have a := e.lane
  have b := e.rot.lane
  have c := e.rot.rot.lane
  unfold cntOne cntTwo
  omega

theorem all_equal (e : Shape A X H d) (m : W ∈ H) (n : V ∈ H)
    (fx : num X W = 3) (fy : num X V = 3) : W = V := by
  have full (T : Region α) (m : T ∈ H) (f : num X T = 3) :
      T = retain A X := by
    have ax := e.max (e.full _ m f)
    have bx := of_max e.nx (show X.length ≤ num X T by rw [e.lx,f];omega)
    exact incl_antisymm (e.inside _ m) (fun z v => v.elim (ax z) (bx z))
  exact (full _ m fx).trans (full _ n fy).symm

theorem zero_cost (e : Shape A X H 0) (basic : ∀ a ∈ A, labels [a] ∈ H) :
    231 ≤ mass H (fun W => zeroCharge (num A W) (num X W)) := by
  have upper : mass H (fun W => unitI (num X W = 3)) ≤ 1 := by
    apply one_bound e.nd (by omega) (fun _ _ => (unit_range _).2)
    exact fun _ m _ n w v => all_equal e m n (unit_pos.mp w) (unit_pos.mp v)
  have lower : 6 ≤ mass H (fun W => unitI (num A W = 1 ∧ num X W = 0)) := by
    let inject : α → Region α := fun a => labels [a]
    have eq (a b : α) (h : inject a = inject b) : a=b := by
      have ab : inject b a := h ▸ (show inject a a by simp [inject,labels])
      simpa [inject,labels] using ab
    have nd : (A.map inject).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact e.na.imp (fun n same => n (eq _ _ same))
    have sub : (A.map inject) ⊆ select H (fun W => num A W = 1 ∧ num X W = 0) := by
      intro W v
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp v
      refine selected.mpr ⟨basic a m,num_single e.na m,num_zero.mpr ?_⟩
      intro b n hit
      exact e.dis a m ((show b=a by simpa [inject,labels] using hit) ▸ n)
    have hi := nd.length_le_of_subset sub
    rw [List.length_map,e.la] at hi
    unfold unitI
    rw [tally]
    omega
  unfold zeroCharge
  rw [mass_sub,mass_times,mass_times]
  omega

theorem zero_score (e : Shape A [x,y,z] H 0) (basic : ∀ a ∈ A, labels [a] ∈ H) :
    mass H (val A [x,y,z]) < 0 := by
  have comp := compare_normal e (fun W => zeroCharge (num A W) (num [x,y,z] W))
    (fun W m => (chart e m).1)
  have t := count_bounds A x y z H
  have p := zero_cost e basic
  omega

theorem high_score (e : Shape A X H d) (high : 3 ≤ d) :
    mass H (val A X) ≤ 0 := by
  have p : mass H (val A X) ≤ 0 * (H.length:Int) := by
    apply point_bound
    intro W m
    exact (chart e m).2.2.2 (by have := e.rank W m; omega)
  omega

set_option pp.fullNames true
#print axioms prices
#print axioms zero_score
#print axioms high_score

end
end H7SixCore

