import H7Branches

/-! R08. Direct signed incidences for a fixed list of representatives.
A quadrangle is specified by its six actual frozen pairs and the four
noncollinear triples. There is no hypothesis of a paying pair for each row.
The proof works on projected traces of the original omission system. -/
namespace H7Quadrangle
open FranklGenerators H7Exchange H7RankCap H7Branches Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {S W D : Region α}
variable {E : List (α × α)} {e f : α × α} {x y : α}
variable {H L : List (Region α)} {J : List α}

structure Leaves (F : Region α → Prop) (S : Region α) : Prop where
  deep : ∀ x, S x → Depth F (step F zero x) 2
  sep : ∀ x y, S x → S y → x ≠ y → ¬ step F zero x y

structure Reps (F : Region α → Prop) (S : Region α) (E : List (α × α)) : Prop where
  nd : E.Nodup
  ends : ∀ e ∈ E, S e.1 ∧ S e.2 ∧ e.1 ≠ e.2
  distinct : ∀ e ∈ E, ∀ f ∈ E, pair F e.1 e.2 = pair F f.1 f.2 → e = f

def Quad (F : Region α → Prop) (E : List (α × α)) : Prop :=
  ∃ a b c d, (a,b) ∈ E ∧ (a,c) ∈ E ∧ (a,d) ∈ E ∧
    (b,c) ∈ E ∧ (b,d) ∈ E ∧ (c,d) ∈ E ∧
    ¬ pair F a b c ∧ ¬ pair F a b d ∧ ¬ pair F a c d ∧ ¬ pair F b c d

def hit (E : List (α × α)) (W : Region α) :=
  E.filter fun e => decide (W e.1 ∧ W e.2)
def miss (E : List (α × α)) (W : Region α) :=
  E.filter fun e => decide (¬ W e.1 ∧ ¬ W e.2)
def score (E : List (α × α)) (W : Region α) : Int :=
  ((hit E W).length : Int) - (miss E W).length
def total (E : List (α × α)) (L : List (Region α)) : Int :=
  (L.map (score E)).sum

theorem mem_hit : e ∈ hit E W ↔ e ∈ E ∧ W e.1 ∧ W e.2 := by simp [hit]
theorem mem_miss : e ∈ miss E W ↔ e ∈ E ∧ ¬ W e.1 ∧ ¬ W e.2 := by simp [miss]

theorem Leaves.pair_depth (s : Leaves F S) (hc : ClosedWhenGood F)
    (sx : S x) (sy : S y) (ne : x ≠ y) (fd : F D) (dx : D x) (dy : D y) :
    Depth F (pair F x y) 3 := by
  have fp := pair_closed hc fd dx dy
  have i : Incl (step F zero x) (pair F x y) :=
    step_le fp (fun _ h => False.elim h) (left _ _ _)
  have e : step F zero x ≠ pair F x y :=
    fun eq => s.sep _ _ sx sy ne (eq.symm ▸ right F x y)
  exact Depth.next (s.deep _ sx) fp ⟨i,e⟩

/-- For every contained edge the original flat is the very same row
closure. This uses only the rank bound on this row, not a global pair cap. -/
theorem recover (s : Leaves F S) (hc : ClosedWhenGood F) (p : Reps F S E)
    (fw : F (cl F W)) (small : ∀ r, Depth F (cl F W) r → r ≤ 3)
    (he : e ∈ hit E W) : pair F e.1 e.2 = cl F W := by
  obtain ⟨edge,wx,wy⟩ := mem_hit.mp he
  obtain ⟨sx,sy,ne⟩ := p.ends _ edge
  have dx := extensive F W _ wx
  have dy := extensive F W _ wy
  have d := s.pair_depth hc sx sy ne fw dx dy
  apply Classical.byContradiction
  intro bad
  have := small _ (Depth.next d fw ⟨pair_le fw dx dy,bad⟩)
  omega

/-- A single pair among the six frozen representatives avoids W. -/
theorem avoiding (q : Quad F E)
    (recov : ∀ e ∈ hit E W, pair F e.1 e.2 = cl F W) :
    ∃ e, e ∈ miss E W := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,abc,abd,acd,bcd⟩ := q
  have forbid : ∀ x y z, (x,y) ∈ E → (¬ pair F x y z) → W x → W y → ¬ W z := by
    intro x y z h n wx wy wz
    have eq : pair F x y = cl F W := recov (x,y) (mem_hit.mpr ⟨h,wx,wy⟩)
    exact n (eq.symm ▸ extensive F W z wz)
  by_cases wa : W a
  · by_cases wb : W b
    · exact ⟨(c,d),mem_miss.mpr ⟨cd,forbid _ _ _ ab abc wa wb,forbid _ _ _ ab abd wa wb⟩⟩
    · by_cases wc : W c
      · exact ⟨(b,d),mem_miss.mpr ⟨bd,wb,forbid _ _ _ ac acd wa wc⟩⟩
      · exact ⟨(b,c),mem_miss.mpr ⟨bc,wb,wc⟩⟩
  · by_cases wb : W b
    · by_cases wc : W c
      · exact ⟨(a,d),mem_miss.mpr ⟨ad,wa,forbid _ _ _ bc bcd wb wc⟩⟩
      · exact ⟨(a,c),mem_miss.mpr ⟨ac,wa,wc⟩⟩
    · exact ⟨(a,b),mem_miss.mpr ⟨ab,wa,wb⟩⟩

/-- The one positive incidence, if any, is paid on the *same* row. -/
theorem rowwise (s : Leaves F S) (hc : ClosedWhenGood F) (p : Reps F S E)
    (q : Quad F E) (fw : F (cl F W))
    (small : ∀ r, Depth F (cl F W) r → r ≤ 3) : score E W ≤ 0 := by
  have recov : ∀ e ∈ hit E W, pair F e.1 e.2 = cl F W :=
    fun _ he => recover s hc p fw small he
  obtain ⟨m,hm⟩ := avoiding q recov
  have nd : (hit E W).Nodup := p.nd.sublist List.filter_sublist
  have uni : ∀ i j t, i ∈ hit E W → j ∈ hit E W →
      (fun _ _ : α × α => True) i t → True → i = j := by
    intro i j _ hi hj _ _
    exact p.distinct i (mem_hit.mp hi).1 j (mem_hit.mp hj).1
      ((recov i hi).trans (recov j hj).symm)
  have := charge (fun _ _ : α × α => True) _ (miss E W) uni nd (fun _ _ => ⟨m,hm,trivial⟩)
  unfold score
  omega

theorem empty_score (E : List (α × α)) : score E zero = -(E.length : Int) := by
  have h : hit E zero = [] := List.filter_eq_nil_iff.mpr (by simp [zero])
  have m : miss E zero = E := List.filter_eq_self.mpr (by simp [zero])
  simp [score,h,m]

theorem full_score (p : Reps F S E) : score E S = (E.length : Int) := by
  have h : hit E S = E := List.filter_eq_self.mpr (by
    intro e he
    exact decide_eq_true ⟨(p.ends e he).1,(p.ends e he).2.1⟩)
  have m : miss E S = [] := List.filter_eq_nil_iff.mpr (by
    intro e he e'
    exact (of_decide_eq_true e').1 (p.ends e he).1)
  simp [score,h,m]

theorem empty_negative (q : Quad F E) : score E zero < 0 := by
  obtain ⟨a,b,_,_,ab,_⟩ := q
  have := List.length_pos_iff_exists_mem.mpr ⟨(a,b),ab⟩
  rw [empty_score]
  omega

theorem total_cons : total E (W :: L) = score E W + total E L := by simp [total]

theorem total_nonpos (h : ∀ W ∈ H, score E W ≤ 0) : total E H ≤ 0 := by
  induction H with
  | nil => simp [total]
  | cons D H ih =>
    have hd := h D (by simp)
    have ht := ih (fun W hw => h W (List.mem_cons_of_mem _ hw))
    rw [total_cons]
    omega

theorem perm_total (E : List (α × α)) (h : H.Perm L) : total E H = total E L := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A true triple or higher system is nonpositive regardless of whether
the empty trace occurs. No intersection closure of the system is assumed. -/
theorem high_layer (s : Leaves F S) (hc : ClosedWhenGood F) (p : Reps F S E)
    (q : Quad F E) (cap : Cap F 6) (nd : J.Nodup) (hi : 3 ≤ J.length)
    (act : ∀ W ∈ H, Branches F S W J) : total E H ≤ 0 := by
  apply total_nonpos
  intro W hw
  have b := act W hw
  apply rowwise s hc p q (b.base hc).1
  intro r d
  have := b.rank hc cap nd d
  omega

/-- A full double system: remove the actual full and empty rows exactly
once, then all other rows satisfy rowwise. The empty trace is an explicit
input, not silently inferred from existence of a full witness. -/
theorem full_double (s : Leaves F S) (hc : ClosedWhenGood F) (p : Reps F S E)
    (q : Quad F E) (cap : Cap F 6) (nd : J.Nodup) (two : J.length = 2)
    (act : ∀ W ∈ H, Branches F S W J) (ndh : H.Nodup)
    (full : S ∈ H) (empty : zero ∈ H) : total E H ≤ 0 := by
  have ne : zero ≠ S := by
    intro eq
    obtain ⟨a,b,_,_,ab,_⟩ := q
    exact (show zero a from eq.symm ▸ (p.ends (a,b) ab).1)
  have empty' := (List.mem_erase_of_ne ne).mpr empty
  have bound : total E ((H.erase S).erase zero) ≤ 0 := by
    apply total_nonpos
    intro W hw
    have gone := List.mem_of_mem_erase hw
    have b := act W (List.mem_of_mem_erase gone)
    have ws : W ≠ S := fun eq => ndh.not_mem_erase (eq ▸ gone)
    exact rowwise s hc p q (b.base hc).1
      (fun _ d => below_full hc cap nd (by omega) (act S full) b ws d)
  rw [perm_total E (List.perm_cons_erase full),total_cons,
      perm_total E (List.perm_cons_erase empty'),total_cons,full_score p,empty_score]
  omega

/-- Interchange the two finite sums using the original upper and lower
lists from R07. In particular nothing is averaged per layer. -/
theorem one_pair (E : List (α × α)) (L : List (Region α)) (sx : S x) (sy : S y) :
    total ((x,y) :: E) (L.map (proj S)) =
      total E (L.map (proj S)) + (up L x y).length - (low L x y).length := by
  induction L with
  | nil => simp [total,up,low]
  | cons A L ih =>
    simp only [List.map_cons,total_cons]
    unfold up low at ih ⊢
    by_cases ax : A x <;> by_cases ay : A y <;>
      simp [score,hit,miss,proj,sx,sy,ax,ay] at * <;> omega

/-- On the true multiset of projections the same representatives have
nonnegative total if the original primal frequencies are at most half. -/
theorem original_nonnegative (E : List (α × α)) (L : List (Region α))
    (ends : ∀ e ∈ E, S e.1 ∧ S e.2)
    (weak : ∀ x, 2 * off L x ≤ L.length) : 0 ≤ total E (L.map (proj S)) := by
  induction E with
  | nil =>
    clear weak
    induction L with
    | nil => simp [total]
    | cons A L ih =>
      have z : score [] (proj S A) = 0 := by simp [score,hit,miss]
      rw [List.map_cons,total_cons,z]
      omega
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨sx,sy⟩ := ends (x,y) (by simp)
    have h := ih (fun e he => ends e (List.mem_cons_of_mem _ he))
    have := pair_identity L x y
    have := weak x
    have := weak y
    rw [one_pair (x := x) (y := y) E L sx sy]
    omega

#check rowwise
#check high_layer
#check full_double
#check original_nonnegative
#print axioms recover
#print axioms avoiding
#print axioms rowwise
#print axioms empty_negative
#print axioms high_layer
#print axioms full_double
#print axioms original_nonnegative
end
end H7Quadrangle
