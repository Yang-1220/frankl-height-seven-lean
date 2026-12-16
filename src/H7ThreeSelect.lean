import H7QTwo
import H7LineSum

/-! Three labels per line in finite omission rows. No assumption of a
finite ambient type, maximal selection, separation or positive transversal
lower bound is supplied to the final theorem. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}


def ThinThree (F : Region α → Prop) (S : List α) :=
  ∀ D, Line F D → (pick S D).length ≤ 3

structure Selection (F : Region α → Prop) (S : List α) : Prop where
  nd : S.Nodup
  thin : ThinThree F S
  maximal : ∀ x, x ∉ S → ¬ ThinThree F (x :: S)

theorem Selection.three (s : Selection F S) (u : x ∉ S) :
    ∃ D, Line F D ∧ D x ∧ (pick S D).length = 3 := by
  apply Classical.byContradiction
  intro no
  apply s.maximal x u
  intro D fd
  have hi := s.thin D fd
  by_cases hd : D x
  · have ne : (pick S D).length ≠ 3 := fun e => no ⟨D,fd,hd,e⟩
    have eq : pick (x :: S) D = x :: pick S D := by simp [pick,hd]
    rw [eq,List.length_cons]; omega
  · simpa [pick,hd] using hi

theorem selection_bound (atoms : ∀ x, labels [x] ∈ L) (nd : S.Nodup) :
    S.length ≤ L.length := by
  have inj : ∀ a b : α, labels [a] = labels [b] → a = b := by
    intro a b e
    have mem : labels [b] a := e ▸ (show labels [a] a by simp [labels])
    simpa [labels] using mem
  have n : (S.map (fun x => labels [x])).Nodup := by
    induction S with
    | nil => simp
    | cons a S ih =>
      obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_,ih tail⟩
      intro mem
      obtain ⟨b,hb,e⟩ := List.mem_map.mp mem
      exact notin (inj b a e ▸ hb)
  have sub : S.map (fun x => labels [x]) ⊆ L := by
    intro D hd
    obtain ⟨a,_,e⟩ := List.mem_map.mp hd
    exact e ▸ atoms a
  simpa using n.length_le_of_subset sub

theorem extend_selection (atoms : ∀ x, labels [x] ∈ L)
    (nd : S.Nodup) (thin : ThinThree F S) (k : Nat)
    (budget : L.length ≤ S.length + k) : ∃ T, Selection F T ∧ S ⊆ T := by
  induction k generalizing S with
  | zero =>
    refine ⟨S,⟨nd,thin,?_⟩,fun _ h => h⟩
    intro x out _
    have b := selection_bound atoms (List.nodup_cons.mpr ⟨out,nd⟩)
    rw [List.length_cons] at b
    omega
  | succ k ih =>
    by_cases h : ∃ x, x ∉ S ∧ ThinThree F (x :: S)
    · obtain ⟨x,out,t⟩ := h
      obtain ⟨T,sel,st⟩ := ih (List.nodup_cons.mpr ⟨out,nd⟩) t
        (by rw [List.length_cons]; omega)
      exact ⟨T,sel,fun _ e => st (List.mem_cons_of_mem _ e)⟩
    · exact ⟨S,⟨nd,thin,fun x out t => h ⟨x,out,t⟩⟩,fun _ e => e⟩

theorem exists_selection (F : Region α → Prop) (atoms : ∀ x, labels [x] ∈ L) :
    ∃ S, Selection F S := by
  have thin : ThinThree F [] := by intro D _; simp [pick]
  obtain ⟨S,p,_⟩ := extend_selection atoms (by simp) thin L.length (by simp)
  exact ⟨S,p⟩

/-- If every actual row containing two omitted labels covered all of
the complement, meeting M would charge those rows plus the artificial
top injectively into actual rows missing the two labels. The repeated
label case x=y is included. -/
theorem complement_escape {k : Nat} (rows : Rows L k) (weak : Weak L)
    (mm : M ∈ L) (nx : ¬ M x) (ny : ¬ M y) :
    ∃ N ∈ L, N x ∧ N y ∧ ∃ z, ¬ M z ∧ ¬ N z := by
  apply Classical.byContradiction
  intro bad
  let restoreM : Region α → Region α := fun R z => R z ∨ ¬ M z
  have nd : (top :: up L x y).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun h => rows.proper (List.mem_filter.mp h).1,
      rows.nodup.sublist List.filter_sublist⟩
  have pay : ∀ G ∈ top :: up L x y, ∃ R ∈ low L x y, restoreM R = G := by
    intro G hg
    rcases List.mem_cons.mp hg with e | hu
    · subst G
      refine ⟨M,by simp [low,mm,nx,ny],?_⟩
      funext z
      exact propext ⟨fun _ => trivial,fun _ => Classical.em (M z)⟩
    have u : G ∈ L ∧ G x ∧ G y := by simpa [up] using hu
    let R : Region α := fun z => G z ∧ M z
    have rr : R ∈ L := rows.meet _ _ u.1 mm
    have miss : ¬ R x ∧ ¬ R y := ⟨fun h => nx h.2,fun h => ny h.2⟩
    refine ⟨R,by simp [low,rr,miss.1,miss.2],?_⟩
    apply incl_antisymm
    · intro z hz
      rcases hz with h | h
      · exact h.1
      · exact Classical.byContradiction (fun ng => bad ⟨G,u.1,u.2.1,u.2.2,z,h,ng⟩)
    · intro z gz
      by_cases mz : M z
      · exact Or.inl ⟨gz,mz⟩
      · exact Or.inr mz
  have bound := charge (fun G R => restoreM R = G) _ _
    (fun _ _ _ _ _ a b => a.symm.trans b) nd pay
  rw [List.length_cons] at bound
  have eq := pair_identity L x y
  have wx := weak x
  have wy := weak y
  omega

theorem exterior_line (s : System F) (p : Selection F S)
    (fm : F M) (l : Line F D) (dx : D x) (mx : ¬ M x)
    (sat : (pick S D).length = 3) :
    ∃ a b, a ∈ ext S M ∧ b ∈ ext S M ∧ D a ∧ D b ∧ a ≠ b := by
  have nd : (pick S D).Nodup := p.nd.sublist List.filter_sublist
  let Y := pick S D
  let Z := ext Y M
  have sum : (pick Y M).length + Z.length = Y.length := by
    unfold Z ext pick
    generalize Y = W
    induction W with
    | nil => simp
    | cons a W ih =>
      by_cases ma : M a <;> simp [ma] at ih ⊢ <;> omega
  have small : (pick Y M).length ≤ 1 := by
    apply Classical.byContradiction; intro no
    obtain ⟨a,b,ha,hb,ne⟩ := two_in
      (show (pick Y M).Nodup from nd.sublist List.filter_sublist) (by omega)
    obtain ⟨ad,am⟩ := picked.mp ha
    obtain ⟨bd,bm⟩ := picked.mp hb
    exact mx (l.force s fm (picked.mp ad).2 (picked.mp bd).2 ne am bm x dx)
  have three : Y.length = 3 := sat
  obtain ⟨a,b,ha,hb,ne⟩ := two_in
    (show Z.Nodup from nd.sublist List.filter_sublist) (by omega)
  obtain ⟨ad,am⟩ := exterior.mp ha
  obtain ⟨bd,bm⟩ := exterior.mp hb
  exact ⟨a,b,exterior.mpr ⟨(picked.mp ad).1,am⟩,exterior.mpr ⟨(picked.mp bd).1,bm⟩,
    (picked.mp ad).2,(picked.mp bd).2,ne⟩

theorem ext_recovers (s : System F) (p : Selection F S) (fm : F M) (fn : F N)
    (inc : Incl (labels (ext S M)) N) : ∀ x, ¬ M x → N x := by
  intro x mx
  by_cases sx : x ∈ S
  · exact inc x (exterior.mpr ⟨sx,mx⟩)
  obtain ⟨D,l,dx,sat⟩ := p.three sx
  obtain ⟨a,b,ha,hb,da,db,ne⟩ := exterior_line s p fm l dx mx sat
  exact l.force s fn da db ne (inc _ ha) (inc _ hb) x dx

/-- Three selected exterior points at every actual row. -/
theorem three_exterior (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (mm : M ∈ L) : 3 ≤ (ext S M).length := by
  obtain ⟨a,_,ma⟩ := outside (show Proper M top from
    ⟨below_top _,fun e => rows.proper (e ▸ mm)⟩)
  have small : ∀ T : List α, T = ext S M → T.length < 3 →
      ∃ x y, ¬ M x ∧ ¬ M y ∧ ∀ N : Region α, N x → N y → Incl (labels T) N := by
    intro T e short
    have out : ∀ t ∈ T, ¬ M t := fun t ht => (exterior.mp (e ▸ ht)).2
    cases T with
    | nil => exact ⟨a,a,ma,ma,by simp [Incl,labels]⟩
    | cons x T =>
      cases T with
      | nil => exact ⟨x,x,out x (by simp),out x (by simp),by simp [Incl,labels]⟩
      | cons y U =>
        have eq : U = [] := List.length_eq_zero_iff.mp (by simp at short; omega)
        subst U
        refine ⟨x,y,out x (by simp),out y (by simp),?_⟩
        intro N nx ny t ht
        simp [labels] at ht
        exact ht.elim (fun eq => eq.symm ▸ nx) (fun eq => eq.symm ▸ ny)
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,mx,my,bind⟩ := small _ rfl (by omega)
  obtain ⟨N,nn,nx,ny,z,mz,nz⟩ := complement_escape rows weak mm mx my
  exact nz (ext_recovers s p mm nn (bind N nx ny) z mz)

theorem actual_selection (rows : Rows L 6) (weak : Weak L) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3) :
    ∃ S, Selection (real L) S ∧ ∀ M ∈ L, 3 ≤ (ext S M).length := by
  obtain ⟨S,p⟩ := exists_selection (real L) atoms
  exact ⟨S,p,fun _ mm => three_exterior rows weak (of_rows rows bottom atoms pc) p mm⟩

#check actual_selection
#print axioms exists_selection
#print axioms complement_escape
#print axioms exterior_line
#print axioms ext_recovers
#print axioms three_exterior
#print axioms actual_selection
end
end H7Three
