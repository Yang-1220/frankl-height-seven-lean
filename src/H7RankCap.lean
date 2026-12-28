import H7Exchange

/-! Rank cap from actual pair counts alone. No incidence separation, finite
ground, terminal successors or assumed rank bound on singleton closures. -/
namespace H7RankCap
open FranklGenerators H7Exchange Classical
noncomputable section
universe u
variable {α : Type u}

def zero : Region α := fun _ => False
def up (L : List (Region α)) (x y : α) := L.filter fun A => decide (A x ∧ A y)
def low (L : List (Region α)) (x y : α) := L.filter fun A => decide (¬ A x ∧ ¬ A y)
structure Counts (F : Region α → Prop) (L : List (Region α)) : Prop where
  exactRows : ∀ D, D ∈ L ↔ F D
  nodup : L.Nodup
  bottom : F zero
  meets : InterClosed F
  balance : ∀ x y, x ≠ y → (low L x y).length ≤ (up L x y).length

variable {F : Region α → Prop} {L : List (Region α)}
variable {x y z : α} {A B D M N : Region α} {n : Nat}

theorem Counts.good (c : Counts F L) : ClosedWhenGood F :=
  closed_of_finite_meets F c.meets L (fun D => (c.exactRows D).mpr)

theorem mem_low (c : Counts F L) : D ∈ low L x y ↔ F D ∧ ¬ D x ∧ ¬ D y := by
  simp [low,c.exactRows]

theorem mem_up (c : Counts F L) : D ∈ up L x y ↔ F D ∧ D x ∧ D y := by
  simp [up,c.exactRows]

theorem Counts.pair (c : Counts F L) (ne : x ≠ y) : F (H7Exchange.pair F x y) := by
  have hlo : zero ∈ low L x y := (mem_low c).mpr ⟨c.bottom,id,id⟩
  have pos := List.length_pos_iff_exists_mem.mpr ⟨zero,hlo⟩
  obtain ⟨D,hd⟩ := List.length_pos_iff_exists_mem.mp (Nat.lt_of_lt_of_le pos (c.balance _ _ ne))
  obtain ⟨d,s,t⟩ := (mem_up c).mp hd
  exact pair_closed c.good d s t

theorem charge {β : Type u} (R : β → β → Prop) (U V : List β)
    (unique : ∀ i j s, i ∈ U → j ∈ U → R i s → R j s → i = j)
    (nd : U.Nodup) (pay : ∀ i ∈ U, ∃ s ∈ V, R i s) : U.length ≤ V.length := by
  induction U generalizing V with
  | nil => simp
  | cons i U ih =>
    obtain ⟨s,sv,rs⟩ := pay i (by simp)
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have ex : ∀ j ∈ U, ∃ t ∈ V.erase s, R j t := by
      intro j hj
      obtain ⟨t,tv,rt⟩ := pay j (List.mem_cons_of_mem _ hj)
      have e : t ≠ s := by
        intro eq
        subst t
        have ji := unique j i s (List.mem_cons_of_mem _ hj) (by simp) rt rs
        exact out (ji ▸ hj)
      exact ⟨t,(List.mem_erase_of_ne e).mpr tv,rt⟩
    have bound := ih (V.erase s) (fun j k w hj hk =>
      unique j k w (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ hk)) nd' ex
    rw [List.length_erase_of_mem sv] at bound
    have := List.length_pos_iff_exists_mem.mpr ⟨s,sv⟩
    simp only [List.length_cons]
    omega

/-- At depth at least three, A has D < B < A with D nonempty. -/
theorem chain3 (h : Depth F A n) (l : 3 ≤ n) :
    ∃ D B, F D ∧ F B ∧ D ≠ zero ∧ Proper D B ∧ Proper B A := by
  cases h with
  | base => omega
  | @next B _ k hb _ ib =>
    cases hb with
    | base => omega
    | @next D _ r hd fb idb =>
      cases hd with
      | base => omega
      | next _ fd ic =>
        obtain ⟨z,hz,_⟩ := outside ic
        exact ⟨_,_,fd,fb,fun e => (show zero z from e ▸ hz),idb,ib⟩

def Spare (F : Region α → Prop) (A : Region α) : Prop :=
  ∃ x y D, x ≠ y ∧ A = pair F x y ∧ F D ∧ D ≠ zero ∧ Incl D A ∧ ¬ D x ∧ ¬ D y

theorem spare_aux (c : Counts F L) (h : A = pair F x y) (fa : F A) (ne : x ≠ y)
    (fd : F D) (fb : F B) (nz : D ≠ zero) (db : Proper D B)
    (ba : Proper B A) (out : ¬ B y) : Spare F A := by
  obtain ⟨z,bz,dz⟩ := outside db
  let Z := step F zero z
  have fz : F Z := step_closed c.good fb (fun _ h => False.elim h) bz
  have ib : Incl Z B := step_le fb (fun _ h => False.elim h) bz
  have zz : Z z := added F zero z
  by_cases hit : Z x
  · have zy : z ≠ y := fun e => out (e ▸ bz)
    have fy := c.pair zy
    have ay : A y := h.symm ▸ right F x y
    have ix : pair F z y x := step_le fy (fun _ e => False.elim e) (left _ _ _) _ hit
    have ax : Incl A (pair F z y) := by rw [h]; exact pair_le fy ix (right _ _ _)
    exact ⟨z,y,D,zy,incl_antisymm ax (pair_le fa (ba.1 _ bz) ay),
      fd,nz,incl_trans db.1 ba.1,dz,fun dy => out (db.1 _ dy)⟩
  · exact ⟨x,y,Z,ne,h,fz,fun e => (show zero z from e ▸ zz),
      incl_trans ib ba.1,hit,fun hy => out (ib _ hy)⟩

theorem spare (c : Counts F L) (h : A = pair F x y) (ne : x ≠ y)
    (d : Depth F A n) (l : 3 ≤ n) : Spare F A := by
  obtain ⟨D,B,fd,fb,nz,db,ba⟩ := chain3 d l
  by_cases by' : B y
  · have bx : ¬ B x := by
      intro t
      have i : Incl A B := by rw [h]; exact pair_le fb t by'
      exact ba.2 (incl_antisymm ba.1 i)
    exact spare_aux c (h.trans (pair_comm _ _ _)) (depth_closed F d)
      (Ne.symm ne) fd fb nz db ba bx
  · exact spare_aux c h (depth_closed F d) ne fd fb nz db ba by'

def PairMax (F : Region α → Prop) (A : Region α) : Prop :=
  ∀ x y, x ≠ y → ¬ Proper A (pair F x y)

/-- An external point's singleton closure avoids both endpoints. -/
theorem fresh (c : Counts F L) (mx : PairMax F A) (h : A = pair F x y)
    (nz : ¬ A z) : ¬ step F zero z x := by
  intro he
  have zy : z ≠ y := fun e => nz (e.symm ▸ (h.symm ▸ right F x y))
  have fy := c.pair zy
  have ix : pair F z y x := step_le fy (fun _ e => False.elim e) (left _ _ _) _ he
  have ax : Incl A (pair F z y) := by rw [h]; exact pair_le fy ix (right _ _ _)
  exact mx z y zy ⟨ax,fun e => nz (e.symm ▸ left F z y)⟩

def Receipt (A M S : Region α) : Prop :=
  (M = A ∧ S = zero) ∨ (Incl S M ∧ ∃ z, S z ∧ ¬ A z)

theorem receipt_unique (c : Counts F L) (cap : Cap F (n+2))
    (d : Depth F A (n+1)) (h : A = pair F x y)
    (M N S : Region α) (u : M ∈ up L x y) (v : N ∈ up L x y)
    (hm : Receipt A M S) (hn : Receipt A N S) : M = N := by
  obtain ⟨fm,mx,my⟩ := (mem_up c).mp u
  obtain ⟨fn,nx,ny⟩ := (mem_up c).mp v
  have am : Incl A M := by rw [h]; exact pair_le fm mx my
  have an : Incl A N := by rw [h]; exact pair_le fn nx ny
  rcases hm with ⟨ma,se⟩ | ⟨sm,z,sz,nz⟩
  · rcases hn with ⟨na,_⟩ | ⟨_,z,sz,_⟩
    · exact ma.trans na.symm
    · exact False.elim (show zero z from se ▸ sz)
  · rcases hn with ⟨_,se⟩ | ⟨sn,_⟩
    · exact False.elim (show zero z from se ▸ sz)
    · have f := c.meets _ _ fm fn
      have i : Incl A (fun w => M w ∧ N w) := fun w t => ⟨am w t,an w t⟩
      have hit : M z ∧ N z := ⟨sm _ sz,sn _ sz⟩
      have e := complete cap d fm f i (fun _ t => t.1) nz hit
      have g := complete cap d fn f i (fun _ t => t.2) nz hit
      exact e.symm.trans g

theorem no_max (c : Counts F L) (cap : Cap F (n+2)) (l : 2 ≤ n)
    (d : Depth F A (n+1)) (h : A = pair F x y) (ne : x ≠ y) (mx : PairMax F A) :
    False := by
  obtain ⟨p,q,D,pq,e,fd,nz,da,dp,dq⟩ := spare c h ne d (by omega)
  have dl : D ∈ low L p q := (mem_low c).mpr ⟨fd,dp,dq⟩
  have pay : ∀ M ∈ up L p q, ∃ S ∈ (low L p q).erase D, Receipt A M S := by
    intro M hm
    obtain ⟨fm,mp,mq⟩ := (mem_up c).mp hm
    have i : Incl A M := by rw [e]; exact pair_le fm mp mq
    by_cases eq : M = A
    · exact ⟨zero,(List.mem_erase_of_ne (Ne.symm nz)).mpr
        ((mem_low c).mpr ⟨c.bottom,id,id⟩),Or.inl ⟨eq,rfl⟩⟩
    · obtain ⟨z,mz,az⟩ := outside (show Proper A M from ⟨i,Ne.symm eq⟩)
      let Z := step F zero z
      have zz : Z z := added F zero z
      have zd : Z ≠ D := fun eq' => az (da _ (eq' ▸ zz))
      have fz : F Z := step_closed c.good fm (fun _ t => False.elim t) mz
      have zl : Z ∈ low L p q := (mem_low c).mpr
        ⟨fz,fresh c mx e az,fresh c mx (e.trans (pair_comm _ _ _)) az⟩
      exact ⟨Z,(List.mem_erase_of_ne zd).mpr zl,Or.inr
        ⟨step_le fm (fun _ t => False.elim t) mz,z,zz,az⟩⟩
  have nd : (up L p q).Nodup := c.nodup.sublist List.filter_sublist
  have bound := charge (Receipt A) _ _ (receipt_unique c cap d e) nd pay
  rw [List.length_erase_of_mem dl] at bound
  have := c.balance p q pq
  have := List.length_pos_iff_exists_mem.mpr ⟨D,dl⟩
  omega

theorem shorten {k r : Nat} (d : Depth F A r) (l : k ≤ r) : Depth F A k := by
  induction d generalizing k with
  | base f =>
    have : k = 0 := by omega
    rw [this]
    exact Depth.base f
  | next prev f inc ih =>
    cases k with
    | zero => exact Depth.base f
    | succ k => exact Depth.next (ih (by omega)) f inc

/-- For a pair-balanced meet system of height ≤ n+2 strict steps, n≥2,
every point pair has depth ≤ n. All quantifiers are over actual rows. -/
theorem rank_cap (c : Counts F L) (cap : Cap F (n+2)) (l : 2 ≤ n) :
    PairCap F n := by
  intro x y xy _ r d
  apply Classical.byContradiction
  intro bad
  have deep : Depth F (pair F x y) (n+1) := shorten d (by omega)
  apply no_max c cap l deep rfl xy
  intro p q pq larger
  have full := Depth.next deep (c.pair pq) larger
  have d' : Depth F (pair F p q) (n+1) := shorten full (by omega)
  apply no_max c cap l d' rfl pq
  intro v w vw evenLarger
  have := cap _ _ (Depth.next full (c.pair vw) evenLarger)
  omega

/-- Rank-four common target with no assumed pair cap, reduction to terminals,
bound on the number of isolated points, or two-sided blocking assumption. -/
theorem rank_four_shared_from_counts (c : Counts F L) (cap : Cap F 6)
    (eb : B = pair F x y) (da : Depth F A 4) (db : Depth F B 4)
    (ha : Debt F A M) (hb : Debt F B M)
    (xy : x ≠ y) (blockB : Blocked F B M x y)
    (common : ∃ p, A = pair F x p ∨ A = pair F y p) : A = B :=
  rank_four_shared c.meets L (fun D => (c.exactRows D).mpr) cap
    (rank_cap c cap (by decide)) eb da db ha hb xy blockB common


/-- In an omission family this is the frequency in the original family. -/
def off (L : List (Region α)) (x : α) := (L.filter fun D => decide (¬ D x)).length

theorem pair_identity (L : List (Region α)) (x y : α) :
    L.length + (low L x y).length = (up L x y).length + off L x + off L y := by
  induction L with
  | nil => simp [low,up,off]
  | cons D L ih =>
    unfold low up off at ih ⊢
    by_cases dx : D x <;> by_cases dy : D y <;>
      simp [dx,dy] at * <;> omega

theorem rank_cap_from_frequencies (exactRows : ∀ D, D ∈ L ↔ F D)
    (nd : L.Nodup) (bottom : F zero) (meets : InterClosed F)
    (weak : ∀ x, 2 * off L x ≤ L.length)
    (cap : Cap F (n+2)) (l : 2 ≤ n) : PairCap F n := by
  apply rank_cap (F := F) (L := L) _ cap l
  refine ⟨exactRows,nd,bottom,meets,?_⟩
  intro x y _
  have a := weak x
  have b := weak y
  have e := pair_identity L x y
  omega

#check rank_cap_from_frequencies
#print axioms pair_identity
#print axioms rank_cap_from_frequencies

#check rank_cap
#check rank_four_shared_from_counts
#print axioms charge
#print axioms spare
#print axioms fresh
#print axioms receipt_unique
#print axioms no_max
#print axioms rank_cap
#print axioms rank_four_shared_from_counts
end
end H7RankCap
