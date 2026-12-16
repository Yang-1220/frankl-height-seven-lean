import Init
/-!
Exact local trace audit for the H7 pure-flower argument.
Letters P,a,x,y,u,v,w are bit values 1,2,4,8,16,32,64.
All arithmetic is ordinary unbounded Nat arithmetic. No code-generation oracle
is trusted; the applications below reduce the Boolean checker in the kernel.
-/
namespace H7Trace

def letters : List Nat := [1,2,4,8,16,32,64]
def sub (m t : Nat) : Bool := (m &&& t) == m
def width (t : Nat) : Nat :=
  (t &&& 1) + ((t >>> 1) &&& 1) + ((t >>> 2) &&& 1) + ((t >>> 3) &&& 1) +
  ((t >>> 4) &&& 1) + ((t >>> 5) &&& 1) + ((t >>> 6) &&& 1)

def weight (t : Nat) : Nat := 8 * width t + 2 * width (t &&& 13)
def gain (t : Nat) : Nat := weight t - 31
def loss (t : Nat) : Nat := 31 - weight t

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::r => f a + total f r

structure Mode where
  single : Bool
  minimum : Nat
  seed : Nat

def allowance (c : Mode) : Nat := if c.single && (c.minimum != 0) then 8 else 0
def initial (c : Mode) : List Nat :=
  if c.seed == 0 then [c.minimum] else [0,c.seed,14]

def legal (c : Mode) (i t : Nat) : Bool :=
  sub i t && sub c.minimum t && decide (width t ≤ 3) && !(sub 3 t) &&
  (!(sub 12 t) || sub 2 t) &&
  !(c.seed == 0 && t == 14 && (i == 4 || i == 8))

def ins (x : Nat) (K : List Nat) : List Nat := if K.contains x then K else x::K
def hits (x : Nat) : List Nat → List Nat → List Nat
  | [], K => K
  | i::r, K => hits x r (ins (i &&& x) K)
def close (x : Nat) (K : List Nat) : List Nat := hits x K (ins x K)
def wants (c : Mode) (K : List Nat) (i : Nat) : Bool :=
  K.any (sub i) && !(K.any (legal c i))
def fits (c : Mode) (K : List Nat) (i t : Nat) : Bool :=
  legal c i t && K.all (fun q => !(sub i q) || sub t q)

def finish (c : Mode) (g : Nat) : Nat → List Nat → Bool
  | 0, K => decide (g ≤ total loss K + allowance c)
  | k+1, K =>
    if g ≤ total loss K + allowance c then true
    else if !c.single then false
    else match letters.find? (wants c K) with
      | none => false
      | some i => (List.range 128).all fun t =>
        !(fits c K i t) || finish c g k (close t K)

def visit (c : Mode) : List Nat → List Nat → Nat → Bool
  | [], K, g => finish c g 7 K
  | t::r, K, g =>
    if g + total gain (t::r) ≤ total loss K + allowance c then true
    else if K.contains t then visit c r K (g+gain t)
    else visit c r (close t K) (g+gain t) && visit c r K g

def test (c : Mode) (todo : List Nat) : Bool := visit c todo (initial c) 0


/- Soundness for an arbitrary finite family of masks. -/
def Known (H K : List Nat) : Prop := K.Nodup ∧ ∀ i, i ∈ K → i ∈ H
def Meet (H : List Nat) : Prop := ∀ i, i ∈ H → ∀ t, t ∈ H → (i &&& t) ∈ H
def Minima (c : Mode) (H : List Nat) : Prop :=
  c.single = true → ∀ i, i ∈ letters → ∀ q, q ∈ H → sub i q = true →
    ∃ t, t ∈ H ∧ t < 128 ∧ legal c i t = true ∧
      ∀ z, z ∈ H → sub i z = true → sub t z = true

variable {c : Mode} {H K : List Nat} {t : Nat}

theorem total_erase (f : Nat → Nat) (h : t ∈ H) :
    total f H = f t + total f (H.erase t) := by
  induction H with
  | nil => simp at h
  | cons i L ih =>
    by_cases hi : i = t
    · subst i; simp [total]
    · have he := ih ((List.mem_cons.mp h).resolve_left (Ne.symm hi))
      simp [List.erase_cons_tail, hi, total]
      omega

theorem total_le (f : Nat → Nat) (nd : H.Nodup)
    (h : ∀ a, a ∈ H → 0 < f a → a ∈ K) : total f H ≤ total f K := by
  induction H generalizing K with
  | nil => simp [total]
  | cons a L ih =>
    obtain ⟨hna,nd'⟩ := List.nodup_cons.mp nd
    by_cases p : 0 < f a
    · have ha := h a (List.mem_cons_self ..) p
      have subl : ∀ t, t ∈ L → 0 < f t → t ∈ K.erase a := by
        intro t ht hpos
        have ne : t ≠ a := by intro e; subst t; exact hna ht
        exact (List.mem_erase_of_ne ne).mpr (h t (List.mem_cons_of_mem _ ht) hpos)
      have hi := ih nd' subl
      rw [total, total_erase f ha]
      omega
    · have hi := ih nd' (K:=K) (fun i hi => h i (List.mem_cons_of_mem _ hi))
      rw [total]
      omega

theorem known_loss (k : Known H K) : total loss K ≤ total loss H :=
  total_le _ k.1 (fun i hi _ => k.2 i hi)

theorem known_ins (k : Known H K) (th : t ∈ H) : Known H (ins t K) := by
  unfold ins
  split
  · exact k
  · rename_i neg
    have nt : t ∉ K := fun h => neg (List.contains_iff_mem.mpr h)
    refine ⟨List.nodup_cons.mpr ⟨nt,k.1⟩,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e | h
    · exact e.symm ▸ th
    · exact k.2 i h

theorem known_hits (meet : Meet H) (th : t ∈ H) (k : Known H K)
    (L : List Nat) (h : ∀ x, x ∈ L → x ∈ H) : Known H (hits t L K) := by
  induction L generalizing K with
  | nil => exact k
  | cons i r ih =>
    exact ih (known_ins k (meet i (h i (List.mem_cons_self ..)) _ th))
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem known_close (meet : Meet H) (k : Known H K) (th : t ∈ H) :
    Known H (close t K) :=
  known_hits meet th (known_ins k th) K k.2

def live (H : List Nat) (t : Nat) : Nat := if H.contains t then gain t else 0

theorem live_le (H L : List Nat) : total (live H) L ≤ total gain L := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons i L ih =>
    simp only [total,live]
    split <;> omega

theorem gain_live (H : List Nat) : total gain H = total (live H) H := by
  suffices ∀ L : List Nat, (∀ t, t ∈ L → t ∈ H) → total gain L = total (live H) L from
    this H (fun _ h => h)
  intro L
  induction L with
  | nil => intro; rfl
  | cons i L ih =>
    intro h
    have mem := List.contains_iff_mem.mpr (h i (List.mem_cons_self ..))
    have e : live H i = gain i := by simp only [live,mem,ite_true]
    rw [total, total, e, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem live_cover (nd : H.Nodup) (cover : ∀ t, t ∈ H → 0 < gain t → t ∈ K) :
    total gain H ≤ total (live H) K := by
  rw [gain_live]
  apply total_le _ nd
  intro i hi hp
  apply cover i hi
  simpa [live,hi] using hp

theorem finish_ok (meet : Meet H) (mn : Minima c H) (g : Nat) (f : Nat)
    (k : Known H K) (pass : finish c g f K = true) :
    g ≤ total loss H + allowance c := by
  have kl := known_loss k
  induction f generalizing K with
  | zero =>
    simp only [finish, decide_eq_true_eq] at pass
    omega
  | succ n ih =>
    rw [finish] at pass
    split at pass
    · omega
    · split at pass
      · contradiction
      · rename_i isS
        have single : c.single=true := by simpa using isS
        cases eq : letters.find? (wants c K) with
        | none => simp only [eq] at pass; contradiction
        | some i =>
          simp only [eq] at pass
          have need : wants c K i = true := List.find?_some eq
          unfold wants at need
          have active : K.any (sub i) = true := ((Bool.and_eq_true _ _).mp need).1
          obtain ⟨q,hq,aq⟩ := List.any_eq_true.mp active
          obtain ⟨t,th,lt,leg,small⟩ := mn single i (List.mem_of_find?_eq_some eq) q (k.2 q hq) aq
          have ft : fits c K i t = true := by
            apply (Bool.and_eq_true _ _).mpr
            refine ⟨leg,List.all_eq_true.mpr ?_⟩
            intro z hz
            by_cases h : sub i z = true
            · simp only [small z (k.2 z hz) h,Bool.or_true]
            · simp [h]
          have chosen := List.all_eq_true.mp pass t (List.mem_range.mpr lt)
          have pf : finish c g n (close t K) = true := by
            simpa only [ft, Bool.not_true, Bool.false_or] using chosen
          have kp := known_close meet k th
          exact ih kp pf (known_loss kp)

theorem visit_ok (meet : Meet H) (mn : Minima c H) (L : List Nat) (g : Nat)
    (k : Known H K) (bound : total gain H ≤ g + total (live H) L)
    (pass : visit c L K g = true) :
    total gain H ≤ total loss H + allowance c := by
  induction L generalizing K g with
  | nil =>
    have f := finish_ok meet mn g 7 k pass
    simp only [total] at bound
    omega
  | cons t r ih =>
    rw [visit] at pass
    split at pass
    · have h := live_le H (t::r)
      have hl := known_loss k
      omega
    · split at pass
      · rename_i e
        have th := k.2 t (List.contains_iff_mem.mp e)
        have l : live H t = gain t := by simp [live,th]
        rw [total, l] at bound
        exact ih _ k (by omega) pass
      · obtain ⟨yes,no⟩ := (Bool.and_eq_true _ _).mp pass
        by_cases h : t ∈ H
        · have l : live H t = gain t := by simp [live,h]
          rw [total,l] at bound
          exact ih _ (known_close meet k h) (by omega) yes
        · have l : live H t = 0 := by simp [live,h]
          rw [total,l] at bound
          exact ih _ k (by omega) no

theorem test_sound (L : List Nat) (nd : H.Nodup) (meet : Meet H)
    (mn : Minima c H) (k : Known H (initial c))
    (cover : ∀ t, t ∈ H → 0 < gain t → t ∈ L) (h : test c L = true) :
    total gain H ≤ total loss H + allowance c :=
  visit_ok meet mn L 0 k (by simpa using live_cover nd cover) h

theorem visit_step {t g : Nat} {r : List Nat}
    (yes : visit c r (close t K) (g+gain t) = true)
    (no : visit c r K g = true)
    (fresh : K.contains t = false := by decide +kernel) :
    visit c (t::r) K g = true := by
  rw [visit]
  split
  · rfl
  · simp only [fresh,Bool.false_eq_true,ite_false,yes,no,Bool.and_self]

theorem visit_forced {t g : Nat} {r : List Nat} (mem : K.contains t = true)
    (yes : visit c r K (g+gain t) = true) :
    visit c (t::r) K g = true := by
  rw [visit]
  split
  · rfl
  · exact yes

def cat0 : List Nat := [62,94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106]
def cat1 : List Nat := [62,94,103,110,118,30,43,46,53,57,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106]
def cat2 : List Nat := [62,94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106]
def catD : List Nat := [30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106]

#print axioms test_sound
end H7Trace

