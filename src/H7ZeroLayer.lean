import H7MaskSingle

/-! Actual zero-index bridge for the R16 pure terminal comparison. -/
namespace H7ZeroLayer
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer H7MaskSingle Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {B : Alphabet α}
variable {D E M T : Region α} {H : List (Region α)} {g : Geometry F B}
variable {i c p : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

/-- Additional geometric data. The old four-letter layer need only exhibit
one strategy; no new layer inequalities or capacity estimates are assumed.
The two separation implications are the four-terminal lemma in R16 §3. -/
structure ZeroData (g : Geometry F B) where
  target : Region α
  closedM : F target
  mm : mask B target = H7Trace.mMask g.j g.k
  stepX : g.xrow = step F g.arow B.x
  stepY : g.yrow = step F g.arow B.y
  bottom : F zero
  roots : Roots F B
  escape : PetalEscape F B
  cubic : ∃ s4, Active F s4 (labels [B.p,B.a,B.x,B.y]) (labels [B.a,B.x,B.y])
    (labels [B.u,B.v,B.w])

theorem actual_mask (ex : Exact F s B zero H) (t : Nat) :
    t ∈ masks B H ↔ ∃ D, F D ∧ mask B D = t := by
  constructor
  · intro h
    obtain ⟨W,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨D,fd,rfl⟩ := empty_index.mp ((ex.2.2 _).mp hw)
    exact ⟨D,fd,(project_mask B D).symm⟩
  · rintro ⟨D,fd,rfl⟩
    exact List.mem_map.mpr ⟨proj (retained B) D,(ex.2.2 _).mpr
      (empty_index.mpr ⟨D,fd,rfl⟩),project_mask B D⟩

theorem maximal6 (cap : Cap F 6) (d : Depth F E 6) (fd : F D) (inc : Incl E D) :
    E = D := by
  apply Classical.byContradiction
  intro ne
  have z := cap _ _ (Depth.next d fd ⟨inc,ne⟩)
  omega

theorem same_side (meets : InterClosed F) (cap : Cap F 6) (d : Depth F E 5)
    (fd : F D) (ft : F T) (ed : Incl E D) (et : Incl E T) :
    proj D T = E ∨ D = T := by
  by_cases eq : proj D T = E
  · exact Or.inl eq
  · have d6 : Depth F (proj D T) 6 := Depth.next d (meets _ _ fd ft)
      ⟨fun x h => ⟨ed x h,et x h⟩,Ne.symm eq⟩
    exact Or.inr ((maximal6 cap d6 fd (fun x h => h.1)).symm.trans
      (maximal6 cap d6 ft (fun x h => h.2)))

theorem inX (q : ZeroData g) (fd : F D) (dp : D B.p) (da : D B.a) (dx : D B.x) :
    Incl g.xrow D := by
  rw [q.stepX,g.source]
  exact step_le fd (pair_le fd dp da) dx

theorem inY (q : ZeroData g) (fd : F D) (dp : D B.p) (da : D B.a) (dy : D B.y) :
    Incl g.yrow D := by
  rw [q.stepY,g.source]
  exact step_le fd (pair_le fd dp da) dy

theorem m_low {j k : Nat} (hj : j < 5) (hk : k < 5) :
    (H7Trace.mMask j k &&& 15) = 15 ∧
    (H7Trace.xMask j k &&& 15) = 7 ∧ (H7Trace.yMask j k &&& 15) = 11 := by
  have chk : ((List.range 5).all fun j => (List.range 5).all fun k =>
    (H7Trace.mMask j k &&& 15) == 15 &&
    (H7Trace.xMask j k &&& 15) == 7 && (H7Trace.yMask j k &&& 15) == 11) = true :=
    by decide +kernel
  have bj := List.all_eq_true.mp chk j (List.mem_range.mpr hj)
  have bk := List.all_eq_true.mp bj k (List.mem_range.mpr hk)
  simpa [and_assoc] using bk

theorem low_facts (B : Alphabet α) (D : Region α) :
    ((mask B D &&& 15) = 7 → D B.p ∧ D B.a ∧ D B.x ∧ ¬ D B.y) ∧
    ((mask B D &&& 15) = 11 → D B.p ∧ D B.a ∧ D B.y ∧ ¬ D B.x) ∧
    ((mask B D &&& 15) = 15 → D B.p ∧ D B.a ∧ D B.x ∧ D B.y) := by
  simp only [← sub1 B D,← sub2 B D,← sub4 B D,← sub8 B D]
  let pred (t : Nat) : Bool :=
    (!((t &&& 15) == 7) || (H7Trace.sub 1 t && H7Trace.sub 2 t && H7Trace.sub 4 t &&
      !(H7Trace.sub 8 t))) &&
    (!((t &&& 15) == 11) || (H7Trace.sub 1 t && H7Trace.sub 2 t && H7Trace.sub 8 t &&
      !(H7Trace.sub 4 t))) &&
    (!((t &&& 15) == 15) || (H7Trace.sub 1 t && H7Trace.sub 2 t && H7Trace.sub 4 t &&
      H7Trace.sub 8 t))
  have checks : (List.range 128).all pred = true := by decide +kernel
  have ck := List.all_eq_true.mp checks _ (List.mem_range.mpr (mask_lt B D))
  simp only [pred,Bool.and_eq_true,Bool.or_eq_true] at ck
  grind

theorem target_points (q : ZeroData g) :
    q.target B.p ∧ q.target B.a ∧ q.target B.x ∧ q.target B.y := by
  apply (low_facts B q.target).2.2
  rw [q.mm]
  exact (m_low g.jlt g.klt).1

theorem same_target (q : ZeroData g) (fd : F D)
    (dp : D B.p) (dx : D B.x) (dy : D B.y) : D = q.target := by
  obtain ⟨mp,ma,mx,my⟩ := target_points q
  have fdX := inX q fd dp (g.flower _ fd dx dy) dx
  have fmX := inX q q.closedM mp ma mx
  rcases same_side g.meets g.cap g.depthX fd q.closedM fdX fmX with h|h
  · have xx : (mask B g.xrow &&& 15) = 7 := by
      rw [g.xm]; exact (m_low g.jlt g.klt).2.1
    have no := ((low_facts B g.xrow).1 xx).2.2.2
    exact False.elim (no (h ▸ (show proj D q.target B.y from ⟨dy,my⟩)))
  · exact h

theorem sideX (q : ZeroData g) (fd : F D) (t : (mask B D &&& 15) = 7) :
    mask B D &&& H7Trace.mMask g.j g.k = H7Trace.xMask g.j g.k := by
  obtain ⟨mp,ma,mx,my⟩ := target_points q
  obtain ⟨dp,da,dx,ny⟩ := (low_facts B D).1 t
  rcases same_side g.meets g.cap g.depthX fd q.closedM (inX q fd dp da dx)
      (inX q q.closedM mp ma mx) with h|h
  · rw [← q.mm,← mask_meet,h,g.xm]
  · exact False.elim (ny (h.symm ▸ my))

theorem sideY (q : ZeroData g) (fd : F D) (t : (mask B D &&& 15) = 11) :
    mask B D &&& H7Trace.mMask g.j g.k = H7Trace.yMask g.j g.k := by
  obtain ⟨mp,ma,mx,my⟩ := target_points q
  obtain ⟨dp,da,dy,nx⟩ := (low_facts B D).2.1 t
  rcases same_side g.meets g.cap g.depthY fd q.closedM (inY q fd dp da dy)
      (inY q q.closedM mp ma my) with h|h
  · rw [← q.mm,← mask_meet,h,g.ym]
  · exact False.elim (nx (h.symm ▸ mx))

theorem all_rows (q : ZeroData g) (pred : mask B (sing F B.p) = 1 ||| p)
    (fd : F D) : H7Trace.zeroOK g.j g.k p (mask B D) = true := by
  have pxy : H7Trace.sub 13 (mask B D) = true → mask B D = H7Trace.mMask g.j g.k := by
    intro h
    change H7Trace.sub (1 ||| 12) _ = true at h
    rw [sub_or,sub1,sub12] at h
    rw [same_target q fd h.1 h.2.1 h.2.2,q.mm]
  have flare : H7Trace.sub 12 (mask B D) = true → H7Trace.sub 2 (mask B D) = true := by
    rw [sub12,sub2]
    exact fun h => g.flower D fd h.1 h.2
  have forced : H7Trace.sub 112 (mask B D) = true → H7Trace.sub 6 (mask B D) = true := by
    rw [sub112,sub6]
    exact fun h => g.forced D fd h.1 h.2.1 h.2.2
  have pp : H7Trace.sub 1 (mask B D) = true → H7Trace.sub p (mask B D) = true := by
    intro h
    have u := subset_mask B (force fd ((sub1 B D).mp h))
    rw [pred,sub_or] at u
    exact u.2
  have sx := sideX q fd
  have sy := sideY q fd
  simp only [H7Trace.zeroOK,Bool.and_eq_true,Bool.or_eq_true]
  grind

theorem unique_side (q : ZeroData g) (ex : Exact F s B zero H)
    (hc : c ∈ [7,11]) (hi : i ∈ [16,32,64]) (out : H7Trace.sub i (H7Trace.outside g.j g.k) = true) :
    H7Trace.UniqueAt c i (masks B H) := by
  have no : H7Trace.sub i (mask B q.target) = false := by
    rw [q.mm]
    have chk : ((List.range 5).all fun j => (List.range 5).all fun k =>
      [16,32,64].all fun i => !(H7Trace.sub i (H7Trace.outside j k)) ||
        !(H7Trace.sub i (H7Trace.mMask j k))) = true := by decide +kernel
    have bj := List.all_eq_true.mp chk _ (List.mem_range.mpr g.jlt)
    have bk := List.all_eq_true.mp bj _ (List.mem_range.mpr g.klt)
    have chk' := List.all_eq_true.mp bk i hi
    simpa [out] using chk'
  intro a ha sa b hb sb
  obtain ⟨U,fu,rfl⟩ := (actual_mask ex _).mp ha
  obtain ⟨V,fv,rfl⟩ := (actual_mask ex _).mp hb
  simp only [H7Trace.selected,Bool.and_eq_true,beq_iff_eq] at sa sb
  have il : i ∈ H7Trace.letters := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    simp [H7Trace.letters,hi]
  obtain ⟨z,zb,_,_⟩ := letter B i il
  have uz := (zb U).mp sa.2
  have vz := (zb V).mp sb.2
  have nm : ¬ q.target z := fun hm => by
    have yes := (zb q.target).mpr hm
    rw [no] at yes
    contradiction
  have uni {R : Region α} (d : Depth F R 5) (ru : Incl R U) (rv : Incl R V)
      (rm : Incl R q.target) : mask B U = mask B V := by
    rcases same_side g.meets g.cap d fu fv ru rv with h|h
    · exact False.elim (nm (rm z (h ▸ (show proj U V z from ⟨uz,vz⟩))))
    · rw [h]
  obtain ⟨mp,ma,mx,my⟩ := target_points q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · obtain ⟨up,ua,ux,_⟩ := (low_facts B U).1 sa.1
    obtain ⟨vp,va,vx,_⟩ := (low_facts B V).1 sb.1
    exact uni g.depthX (inX q fu up ua ux) (inX q fv vp va vx) (inX q q.closedM mp ma mx)
  · obtain ⟨up,ua,uy,_⟩ := (low_facts B U).2.1 sa.1
    obtain ⟨vp,va,vy,_⟩ := (low_facts B V).2.1 sb.1
    exact uni g.depthY (inY q fu up ua uy) (inY q fv vp va vy) (inY q q.closedM mp ma my)

theorem cubic_rows (q : ZeroData g) :
    (∃ D, F D ∧ mask B D = 14) ∧ (∃ D, F D ∧ mask B D = 30) ∧
    (∃ D, F D ∧ mask B D = 46) ∧ (∃ D, F D ∧ mask B D = 78) := by
  obtain ⟨s4,⟨st⟩⟩ := q.cubic
  have nd := B.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have eq (t : Region α) : mask B (st.run t) = 14 +
      16 * bit t B.u + 32 * bit t B.v + 64 * bit t B.w := by
    have pname : ¬ st.run t B.p := by
      intro p
      have p' : labels [B.a,B.x,B.y] B.p :=
        st.trace t ▸ (show proj (labels [B.p,B.a,B.x,B.y]) (st.run t) B.p from ⟨by simp [labels],p⟩)
      simp [labels] at p'
      grind
    have ra : st.run t B.a := st.contains t _ (by simp [labels])
    have rx : st.run t B.x := st.contains t _ (by simp [labels])
    have ry : st.run t B.y := st.contains t _ (by simp [labels])
    rw [mask_nat,bit0 _ _ pname,bit1 _ _ ra,bit1 _ _ rx,bit1 _ _ ry]
    simp only [bit,st.bit t B.u (by simp [labels]),st.bit t B.v (by simp [labels]),
      st.bit t B.w (by simp [labels])]
  have uv : B.u ≠ B.v := by grind
  have uw : B.u ≠ B.w := by grind
  have vw : B.v ≠ B.w := by grind
  refine ⟨⟨_,st.real zero,?_⟩,⟨_,st.real (labels [B.u]),?_⟩,
    ⟨_,st.real (labels [B.v]),?_⟩,⟨_,st.real (labels [B.w]),?_⟩⟩
  · rw [eq,bit0 zero B.u id,bit0 zero B.v id,bit0 zero B.w id]
  · simp [eq,bit,labels,Ne.symm uv,Ne.symm uw]
  · simp [eq,bit,labels,uv,Ne.symm vw]
  · simp [eq,bit,labels,uw,vw]

theorem singleton_real {b : α} (closed : ClosedWhenGood F) (fd : F D) (db : D b) :
    F (sing F b) := by
  apply closed
  refine ⟨D,fd,?_⟩
  exact (cl_le_iff F fd).mp (force fd db)

theorem pred_actual (q : ZeroData g) :
    ∃ p ∈ [0,16,32,64], F (sing F B.p) ∧ mask B (sing F B.p) = 1 ||| p := by
  have fp := singleton_real g.closed q.closedM (target_points q).1
  have nd := B.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨_,ta,tx,ty,unique⟩ := q.roots
  let P := sing F B.p
  have na : ¬ P B.a := fun pa => (show B.a ≠ B.p by grind) (ta _ pa)
  have nx : ¬ P B.x := fun px => (show B.x ≠ B.p by grind) (tx _ px)
  have ny : ¬ P B.y := fun py => (show B.y ≠ B.p by grind) (ty _ py)
  have off {b c : α} (bp : b ≠ B.p) (cp : c ≠ B.p) (bc : b ≠ c)
      (pb : P b) : ¬ P c := fun pc => bc (unique B.p b c bp cp pb pc)
  have eq : mask B P = 1 + 16*bit P B.u + 32*bit P B.v + 64*bit P B.w := by
    rw [mask_nat,bit1 P B.p (single_self F B.p),bit0 _ _ na,bit0 _ _ nx,bit0 _ _ ny]
  by_cases u : P B.u
  · have v : ¬ P B.v := off (by grind) (by grind) (by grind) u
    have w : ¬ P B.w := off (by grind) (by grind) (by grind) u
    refine ⟨16,by simp,fp,?_⟩
    rw [eq,bit1 _ _ u,bit0 _ _ v,bit0 _ _ w]; rfl
  by_cases v : P B.v
  · have w : ¬ P B.w := off (by grind) (by grind) (by grind) v
    refine ⟨32,by simp,fp,?_⟩
    rw [eq,bit0 _ _ u,bit1 _ _ v,bit0 _ _ w]; rfl
  by_cases w : P B.w
  · refine ⟨64,by simp,fp,?_⟩
    rw [eq,bit0 _ _ u,bit0 _ _ v,bit1 _ _ w]; rfl
  · refine ⟨0,by simp,fp,?_⟩
    rw [eq,bit0 _ _ u,bit0 _ _ v,bit0 _ _ w]; rfl

theorem atom_test (i t : Nat) (hi : i ∈ [2,4,8,16,32,64]) (bt : t < 128)
    (has : H7Trace.sub i t = true) (small : H7Trace.sub t (14 ||| i) = true)
    (a : H7Trace.sub 2 t = true → i = 2)
    (x : H7Trace.sub 4 t = true → i = 4)
    (y : H7Trace.sub 8 t = true → i = 8) : t = i := by
  have chk : ([2,4,8,16,32,64].all fun i => (List.range 128).all fun t =>
      !(H7Trace.sub i t) || !(H7Trace.sub t (14 ||| i)) ||
      (H7Trace.sub 2 t && i != 2) || (H7Trace.sub 4 t && i != 4) ||
      (H7Trace.sub 8 t && i != 8) || t == i) = true := by decide +kernel
  have r := List.all_eq_true.mp (List.all_eq_true.mp chk i hi) t (List.mem_range.mpr bt)
  simp only [has,small,Bool.or_eq_true,Bool.and_eq_true] at r
  grind

theorem atom (q : ZeroData g) {b : α} (hi : i ∈ [2,4,8,16,32,64])
    (bi : ∀ W, H7Trace.sub i (mask B W) = true ↔ W b)
    (a : B.a = b → i = 2) (x : B.x = b → i = 4) (y : B.y = b → i = 8)
    (d : ∃ D, F D ∧ mask B D = 14 ||| i) :
    ∃ D, F D ∧ mask B D = i := by
  obtain ⟨R,fr,rm⟩ := d
  have rb : R b := (bi R).mp (by rw [rm,H7Trace.sub,Nat.or_comm,absorb]; simp)
  have fs := singleton_real g.closed fr rb
  have small := subset_mask B (force fr rb)
  rw [rm] at small
  obtain ⟨_,ta,tx,ty,_⟩ := q.roots
  refine ⟨_,fs,atom_test _ _ hi (mask_lt _ _) ((bi _).mpr (single_self F b)) small ?_ ?_ ?_⟩
  · exact fun h => a (ta b ((sub2 B _).mp h))
  · exact fun h => x (tx b ((sub4 B _).mp h))
  · exact fun h => y (ty b ((sub8 B _).mp h))

theorem core_rows (q : ZeroData g) (fp : F (sing F B.p))
    (pm : mask B (sing F B.p) = 1 ||| p) :
    ∀ t ∈ H7Trace.required p, ∃ D, F D ∧ mask B D = t := by
  obtain ⟨r,u,v,w⟩ := cubic_rows q
  have nd := B.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have low := m_low g.jlt g.klt
  intro t ht
  simp only [H7Trace.required,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,q.bottom,?_⟩
    rw [mask_nat,bit0 zero B.p id,bit0 zero B.a id,bit0 zero B.x id,
      bit0 zero B.y id,bit0 zero B.u id,bit0 zero B.v id,bit0 zero B.w id]
  · exact ⟨_,fp,pm⟩
  · exact atom q (by simp) (sub2 B) (by grind) (by grind) (by grind) r
  · exact atom q (by simp) (sub4 B) (by grind) (by grind) (by grind) r
  · exact atom q (by simp) (sub8 B) (by grind) (by grind) (by grind) r
  · exact atom q (by simp) (sub16 B) (by grind) (by grind) (by grind) u
  · exact atom q (by simp) (sub32 B) (by grind) (by grind) (by grind) v
  · exact atom q (by simp) (sub64 B) (by grind) (by grind) (by grind) w
  · obtain ⟨R,fr,mr⟩ := r
    refine ⟨proj g.xrow R,g.meets _ _ (depth_closed _ g.depthX) fr,?_⟩
    have y := congrArg (fun t => t &&& 14) low.2.1
    rw [mask_meet,g.xm,mr]
    change (H7Trace.xMask g.j g.k &&& 15) &&& 14 = 6 at y
    rw [Nat.and_assoc,show (15:Nat) &&& 14 = 14 by decide] at y
    exact y
  · obtain ⟨R,fr,mr⟩ := r
    refine ⟨proj g.yrow R,g.meets _ _ (depth_closed _ g.depthY) fr,?_⟩
    have y := congrArg (fun t => t &&& 14) low.2.2
    rw [mask_meet,g.ym,mr]
    change (H7Trace.yMask g.j g.k &&& 15) &&& 14 = 10 at y
    rw [Nat.and_assoc,show (15:Nat) &&& 14 = 14 by decide] at y
    exact y
  · exact r

theorem quartet_off (q : ZeroData g) : ¬ pair F B.x B.y B.u := by
  obtain ⟨R,fr,mr⟩ := (cubic_rows q).1
  have rx := (sub4 B R).mp (by rw [mr]; decide)
  have ry := (sub8 B R).mp (by rw [mr]; decide)
  intro yes
  have has := (sub16 B R).mpr (pair_le fr rx ry _ yes)
  rw [mr] at has
  contradiction

theorem extra_test {t : Nat} (lt : t < 128) (small : H7Trace.sub t 30 = true)
    (u : H7Trace.sub 16 t = true)
    (flower : H7Trace.sub 12 t = true → H7Trace.sub 2 t = true) :
    (H7Trace.sub 4 t = true → H7Trace.sub 2 t ≠ true → t = 20) ∧
    (H7Trace.sub 8 t = true → H7Trace.sub 2 t ≠ true → t = 24) ∧
    (H7Trace.sub 4 t = true → H7Trace.sub 2 t = true → H7Trace.sub 8 t ≠ true → t = 22) ∧
    (H7Trace.sub 8 t = true → H7Trace.sub 2 t = true → H7Trace.sub 4 t ≠ true → t = 26) := by
  have chk : ((List.range 128).all fun t =>
    !(H7Trace.sub t 30) || !(H7Trace.sub 16 t) ||
    (H7Trace.sub 12 t && !(H7Trace.sub 2 t)) ||
    ((!(H7Trace.sub 4 t) || H7Trace.sub 2 t || t == 20) &&
     (!(H7Trace.sub 8 t) || H7Trace.sub 2 t || t == 24) &&
     (!(H7Trace.sub 4 t) || !(H7Trace.sub 2 t) || H7Trace.sub 8 t || t == 22) &&
     (!(H7Trace.sub 8 t) || !(H7Trace.sub 2 t) || H7Trace.sub 4 t || t == 26))) = true :=
       by decide +kernel
  have z := List.all_eq_true.mp chk t (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,Bool.and_eq_true] at z
  grind

theorem extra_rows (q : ZeroData g) (ex : Exact F s B zero H) :
    20 ∈ masks B H ∨ 24 ∈ masks B H ∨ (22 ∈ masks B H ∧ 26 ∈ masks B H) := by
  obtain ⟨T,ft,mt⟩ := (cubic_rows q).2.1
  have tx := (sub4 B T).mp (by rw [mt]; decide)
  have ty := (sub8 B T).mp (by rw [mt]; decide)
  have tu := (sub16 B T).mp (by rw [mt]; decide)
  have sx := pair_closed g.closed ft tx tu
  have sy := pair_closed g.closed ft ty tu
  have bit_small {D : Region α} (d : Incl D T) : H7Trace.sub (mask B D) 30 = true := by
    rw [← mt]; exact subset_mask B d
  have fl {D : Region α} (fd : F D) :
      H7Trace.sub 12 (mask B D) = true → H7Trace.sub 2 (mask B D) = true := by
    rw [sub12,sub2]
    exact fun h => g.flower D fd h.1 h.2
  have a := extra_test (mask_lt B _) (bit_small (pair_le ft tx tu))
    ((sub16 B _).mpr (right _ _ _)) (fl sx)
  have b := extra_test (mask_lt B _) (bit_small (pair_le ft ty tu))
    ((sub16 B _).mpr (right _ _ _)) (fl sy)
  simp only [sub2,sub4,sub8,ne_eq] at a b
  by_cases ax : pair F B.x B.u B.a
  · by_cases ay : pair F B.y B.u B.a
    · have nox : ¬ pair F B.y B.u B.x := fun x =>
        (q.escape B.y B.x (Or.inr ⟨rfl,rfl⟩) B.u (quartet_off q)
          (pair_le sy x (left F B.y B.u))) ax
      have noy : ¬ pair F B.x B.u B.y := fun y =>
        (q.escape B.x B.y (Or.inl ⟨rfl,rfl⟩) B.u (quartet_off q)
          (pair_le sx (left F B.x B.u) y)) ay
      exact Or.inr (Or.inr ⟨(actual_mask ex _).mpr
        ⟨_,sx,a.2.2.1 (left _ _ _) ax noy⟩,
        (actual_mask ex _).mpr ⟨_,sy,b.2.2.2 (left _ _ _) ay nox⟩⟩)
    · exact Or.inr (Or.inl ((actual_mask ex _).mpr ⟨_,sy,b.2.1 (left _ _ _) ay⟩))
  · exact Or.inl ((actual_mask ex _).mpr ⟨_,sx,a.1 (left _ _ _) ax⟩)

theorem zero_base (q : ZeroData g) (ex : Exact F s B zero H) :
    ∃ p, H7Trace.ZeroBase g.j g.k p (masks B H) := by
  obtain ⟨p,hp,fp,pm⟩ := pred_actual q
  refine ⟨p,g.jlt,g.klt,hp,inject_masks B ex.1
    (fun W w => supported B ((ex.2.2 W).mp w)),?_,?_,extra_rows q ex,?_⟩
  · intro t ht
    obtain ⟨D,fd,rfl⟩ := (actual_mask ex t).mp ht
    exact ⟨mask_lt B D,all_rows q pm fd⟩
  · exact fun t ht => (actual_mask ex t).mpr (core_rows q fp pm t ht)
  · exact fun _ hc _ hi out => unique_side q ex hc hi out

theorem zero_layer (q : ZeroData g) (ex : Exact F s B zero H) :
    total (price (coins B)) H < 0 := by
  obtain ⟨_,o⟩ := zero_base q ex
  have z := H7Trace.zero_bound o
  rw [lifted_score]
  omega

set_option pp.fullNames true
#print axioms unique_side
#print axioms core_rows
#print axioms extra_rows
#print axioms zero_base
#print axioms zero_layer
end
end H7ZeroLayer
