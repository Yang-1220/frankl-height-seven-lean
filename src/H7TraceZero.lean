import H7TraceGeometry
/-!
Degree-zero local lemma for the seven-letter score, without any rank
assumption on Px or Py. Each label of D outside M can support at most one
strict extension on each side. The resulting six independent coupons
pay that part of the gain; a direct kernel calculation then bounds the
unpaid part on the entire catalogue of seven-bit traces.
-/
namespace H7Trace

def outside (j k : Nat) : Nat := 16 ||| part j k 0
def mMask (j k : Nat) : Nat := 127 ^^^ outside j k
def zeroOK (j k p t : Nat) : Bool :=
  let m := mMask j k
  (!(sub 12 t) || sub 2 t) &&
  (!(sub 112 t) || sub 6 t) &&
  (!(sub 1 t) || sub p t) &&
  (!(sub 13 t) || t == m) &&
  ((t &&& 15) != 7 || (t &&& m) == xMask j k) &&
  ((t &&& 15) != 11 || (t &&& m) == yMask j k)

def required (p : Nat) : List Nat := [0,1 ||| p,2,4,8,16,32,64,6,10,14]
def selected (c i t : Nat) : Bool := (t &&& 15) == c && sub i t

def UniqueAt (c i : Nat) (H : List Nat) : Prop :=
  ∀ t, t ∈ H → selected c i t = true →
    ∀ s, s ∈ H → selected c i s = true → t = s

structure ZeroBase (j k p : Nat) (H : List Nat) : Prop where
  clsV : j < 5
  clsW : k < 5
  pred : p ∈ [0,16,32,64]
  uniq : H.Nodup
  rows : ∀ t, t ∈ H → t < 128 ∧ zeroOK j k p t = true
  core : ∀ t, t ∈ required p → t ∈ H
  extra : 20 ∈ H ∨ 24 ∈ H ∨ (22 ∈ H ∧ 26 ∈ H)
  sides : ∀ c, c ∈ [7,11] → ∀ i, i ∈ [16,32,64] →
    sub i (outside j k) = true → UniqueAt c i H

def fee (j k c : Nat) : Nat :=
  if outside j k == 112 then 8
  else if outside j k != 16 then 13
  else if c == 7 then 21
  else if yMask j k == 107 then 0 else 13
def coupon (j k c i : Nat) : Nat :=
  if sub i (outside j k) then fee j k c else 0
def payment (j k c i t : Nat) : Nat :=
  if selected c i t then coupon j k c i else 0
def paid (j k c t : Nat) : Nat :=
  payment j k c 16 t + payment j k c 32 t + payment j k c 64 t
def reserve (j k c : Nat) : Nat :=
  coupon j k c 16 + coupon j k c 32 + coupon j k c 64
def residual (j k p t : Nat) : Nat :=
  if zeroOK j k p t then gain t - (paid j k 7 t + paid j k 11 t) else 0
def budget (j k p : Nat) : Nat :=
  total (residual j k p) (List.range 128) + reserve j k 7 + reserve j k 11
def upper (p : Nat) : Nat := if p == 0 then 220 else 210

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem budget_all : ((List.range 5).all fun j => (List.range 5).all fun k =>
    [0,16,32,64].all fun p => decide (budget j k p ≤ upper p)) = true := by
  decide +kernel
#print axioms budget_all

variable {j k p c i : Nat} {H : List Nat}

theorem add_total (f g : Nat → Nat) (L : List Nat) :
    total (fun x => f x + g x) L = total f L + total g L := by
  induction L with
  | nil => rfl
  | cons t L ih => simp only [total,ih]; omega

theorem mono_total {f g : Nat → Nat} (h : ∀ t, t ∈ H → f t ≤ g t) :
    total f H ≤ total g H := by
  induction H with
  | nil => exact Nat.le_refl _
  | cons t L ih =>
    exact Nat.add_le_add (h t (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem empty_payment {L : List Nat}
    (h : ∀ t, t ∈ L → payment j k c i t = 0) :
    total (payment j k c i) L = 0 := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [total,h t (by simp),ih (fun s hs => h s (by simp [hs])),Nat.zero_add]

theorem pay_unique (nd : H.Nodup) (u : UniqueAt c i H) :
    total (payment j k c i) H ≤ coupon j k c i := by
  induction H with
  | nil => exact Nat.zero_le _
  | cons t L ih =>
    obtain ⟨nt,nd'⟩ := List.nodup_cons.mp nd
    rw [total,payment]
    by_cases st : selected c i t = true
    · have ep : total (payment j k c i) L = 0 := by
        apply empty_payment
        intro s hs
        have ns : selected c i s ≠ true := fun ss =>
          nt ((u t (by simp) st s (by simp [hs]) ss).symm ▸ hs)
        simp [payment,ns]
      simp [st,ep]
    · simp only [ite_eq_right st,Nat.zero_add]
      exact ih nd' (fun a ha sa b hb sb => u a (by simp [ha]) sa b (by simp [hb]) sb)

theorem one_coupon (o : ZeroBase j k p H) (hc : c ∈ [7,11]) (hi : i ∈ [16,32,64]) :
    total (payment j k c i) H ≤ coupon j k c i := by
  by_cases out : sub i (outside j k) = true
  · exact pay_unique o.uniq (o.sides c hc i hi out)
  · have ep : total (payment j k c i) H = 0 := by
      apply empty_payment
      intro t _
      simp [payment,coupon,out]
    rw [ep]
    exact Nat.zero_le _

theorem one_side (o : ZeroBase j k p H) (hc : c ∈ [7,11]) :
    total (paid j k c) H ≤ reserve j k c := by
  unfold paid reserve
  rw [add_total,add_total]
  exact Nat.add_le_add (Nat.add_le_add (one_coupon o hc (by simp)) (one_coupon o hc (by simp)))
    (one_coupon o hc (by simp))

theorem zero_gain (o : ZeroBase j k p H) : total gain H ≤ upper p := by
  have a : total gain H ≤ total
      (fun t => residual j k p t + paid j k 7 t + paid j k 11 t) H := by
    apply mono_total
    intro t ht
    rw [residual,ite_eq_left (o.rows t ht).2]
    omega
  rw [add_total,add_total] at a
  have b : total (residual j k p) H ≤ total (residual j k p) (List.range 128) :=
    total_le _ o.uniq (fun t ht _ => List.mem_range.mpr (o.rows t ht).1)
  have d : total gain H ≤ budget j k p :=
    Nat.le_trans a (Nat.add_le_add (Nat.add_le_add b (one_side o (by simp))) (one_side o (by simp)))
  have bj := List.all_eq_true.mp budget_all j (List.mem_range.mpr o.clsV)
  have bk := List.all_eq_true.mp bj k (List.mem_range.mpr o.clsW)
  exact Nat.le_trans d (of_decide_eq_true (List.all_eq_true.mp bk p o.pred))

def lower (p : Nat) : Nat := if p == 0 then 225 else 217

theorem loss_test {L : List Nat}
    (hp : p ∈ [0,16,32,64]) (hl : L ∈ [[20],[24],[22,26]]) :
    (L ++ required p).Nodup ∧ lower p ≤ total loss (L ++ required p) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hl
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;> decide +kernel

theorem zero_loss (o : ZeroBase j k p H) : lower p ≤ total loss H := by
  have lift (L : List Nat) (hl : L ∈ [[20],[24],[22,26]]) (inH : ∀ x, x ∈ L → x ∈ H) :
      lower p ≤ total loss H := by
    obtain ⟨nd,le⟩ := loss_test o.pred hl
    apply Nat.le_trans le
    apply total_le _ nd
    intro t th _
    exact (List.mem_append.mp th).elim (inH t) (o.core t)
  rcases o.extra with h|h|⟨a,b⟩
  · exact lift [20] (by simp) (by simp [h])
  · exact lift [24] (by simp) (by simp [h])
  · exact lift [22,26] (by simp) (by simp [a,b])

theorem zero_bound (o : ZeroBase j k p H) : total gain H < total loss H := by
  have q : upper p < lower p := by unfold upper lower; split <;> decide
  exact Nat.lt_of_le_of_lt (zero_gain o) (Nat.lt_of_lt_of_le q (zero_loss o))

/-- Applies to every higher-degree layer by its trace-width cap. -/
theorem high_bound (h : ∀ t, t ∈ H → t < 128 ∧ width t ≤ 3) :
    total gain H ≤ total loss H := by
  have all : ((List.range 128).all fun t =>
      !decide (width t ≤ 3) || gain t == 0) = true := by decide +kernel
  apply mono_total
  intro t ht
  obtain ⟨bt,sz⟩ := h t ht
  have check := List.all_eq_true.mp all t (List.mem_range.mpr bt)
  have z : gain t = 0 := by simpa [sz] using check
  rw [z]
  exact Nat.zero_le _

#print axioms high_bound
#print axioms zero_bound
end H7Trace
