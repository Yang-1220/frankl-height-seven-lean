import H7TraceCore

/-!
Catalogue bridge. Classes of u,v,w are 0,j,k. Class 0 means outside M,
1 means in A, 2 means in E_x minus A, 3 means in E_y minus A, and 4
means otherwise in M. No ordering of j,k is required in this formalisation.
The row masks a,P,x,y are fixed by the surrounding geometric lemma.
-/
namespace H7Trace

def part (j k b : Nat) : Nat := (if j == b then 32 else 0) ||| (if k == b then 64 else 0)
def aMask (j k : Nat) : Nat := 3 ||| part j k 1
def xMask (j k : Nat) : Nat := aMask j k ||| 4 ||| part j k 2
def yMask (j k : Nat) : Nat := aMask j k ||| 8 ||| part j k 3

def sideOK (a e t : Nat) : Bool := (t &&& (e ^^^ a)) == 0 || t == e

def geo (one : Bool) (j k t : Nat) : Bool :=
  let a := aMask j k
  (if one then decide (width t ≤ 5) else decide (width t ≤ 4)) &&
  (!(sub 12 t) || sub 2 t) &&
  (!(sub 112 t) || sub 6 t) &&
  (!(sub 3 t) || (sub a t && (one || t == a) &&
      sideOK a (xMask j k) t && sideOK a (yMask j k) t))

def cat (one : Bool) (j k : Nat) : List Nat :=
  if one then
    if xMask j k == 103 then
      if yMask j k == 107 then cat2 else cat1
    else cat0
  else catD

def bridge (one : Bool) (j k : Nat) : Bool :=
  (List.range 128).all fun t =>
    !(geo one j k t) || (gain t == 0) || (cat one j k).contains t

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem bridge_all : ([false,true].all fun one => (List.range 5).all fun j =>
    (List.range 5).all fun k => bridge one j k) = true := by decide +kernel

theorem covered {one : Bool} {j k t : Nat} (hj : j < 5) (hk : k < 5)
    (bd : t < 128) (ok : geo one j k t = true) (g : 0 < gain t) :
    t ∈ cat one j k := by
  have b := List.all_eq_true.mp bridge_all one (by cases one <;> simp)
  have bj := List.all_eq_true.mp b j (List.mem_range.mpr hj)
  have bk := List.all_eq_true.mp bj k (List.mem_range.mpr hk)
  have bt := List.all_eq_true.mp bk t (List.mem_range.mpr bd)
  have ne : gain t ≠ 0 := by omega
  simpa [ok,ne] using bt

def doubles : List Nat := [0,1,2,4,5,6,8,9,10,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,96]

theorem smallDouble {b : Nat} (bb : b < 128) (sz : width b ≤ 2) (pa : b ≠ 3) (xy : b ≠ 12) :
    b ∈ doubles := by
  have checks : ((List.range 128).all fun t =>
      !(decide (width t ≤ 2)) || t == 3 || t == 12 || doubles.contains t) = true := by
    decide +kernel
  have bt := List.all_eq_true.mp checks b (List.mem_range.mpr bb)
  simpa [sz,pa,xy] using bt

def singles : List Mode := [⟨true,0,0⟩,⟨true,16,0⟩,⟨true,32,0⟩,⟨true,64,0⟩,⟨true,0,4⟩,⟨true,0,8⟩]

structure Base (one : Bool) (j k m : Nat) (H : List Nat) : Prop where
  clsV : j < 5
  clsW : k < 5
  uniq : H.Nodup
  meet : Meet H
  minimum : m ∈ H
  rows : ∀ t, t ∈ H → t < 128 ∧ sub m t = true ∧ geo one j k t = true

/-- The two singleton implications are supplied by the four-terminal argument.
No restriction on Px or Py occurring in a least trace is imposed. -/
def Witnesses (H : List Nat) : Prop :=
  ∀ i, i ∈ letters → ∀ q, q ∈ H → sub i q = true →
    ∃ t, t ∈ H ∧ sub i t = true ∧ width t ≤ 3 ∧ sub 3 t = false ∧
    (∀ z, z ∈ H → sub i z = true → sub t z = true) ∧
    (i = 4 → t = 14 → 8 ∈ H) ∧ (i = 8 → t = 14 → 4 ∈ H)

variable {one : Bool} {j k m seed : Nat} {H : List Nat}

theorem catalogue_cover (o : Base one j k m H) :
    ∀ t, t ∈ H → 0 < gain t → t ∈ (cat one j k).filter (sub m) := by
  intro t th p
  obtain ⟨bd,subm,st⟩ := o.rows t th
  exact List.mem_filter.mpr ⟨covered o.clsV o.clsW bd st p,subm⟩

theorem least_ok (o : Base true j k m H) (wi : Witnesses H)
    (reg : seed = 0 → 14 ∈ H → 4 ∉ H ∧ 8 ∉ H) :
    Minima ⟨true,m,seed⟩ H := by
  intro _ i ih q qh iq
  obtain ⟨t,th,it,sz,pa,le,hx,hy⟩ := wi i ih q qh iq
  obtain ⟨bd,subm,st⟩ := o.rows t th
  have xy : (!(sub 12 t) || sub 2 t) = true := by
    simp only [geo, Bool.and_eq_true] at st
    exact st.1.1.2
  have f : (seed == 0 && t == 14 && (i == 4 || i == 8)) = false := by
    by_cases z : seed = 0
    · by_cases r : t = 14
      · have b := reg z (r ▸ th)
        have n4 : i ≠ 4 := fun e => b.2 (hx e r)
        have n8 : i ≠ 8 := fun e => b.1 (hy e r)
        simp [n4,n8]
      · simp [r]
    · simp [z]
  exact ⟨t,th,bd,by simp only [legal,it,subm,decide_eq_true sz,pa,xy,f,
    Bool.not_false,Bool.and_self],le⟩
#print axioms bridge_all
end H7Trace

