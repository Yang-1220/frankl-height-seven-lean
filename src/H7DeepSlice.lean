import H7RankFourFinal

/-! No deep singleton. Work in the slice at one arbitrary point p, not
necessarily terminal. We never assume stars or unique predecessors here. -/
namespace H7DeepSlice
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7PetalSlots H7PureGreedy H7RankFourAccounts
open H7RankFourClaims H7RankFourPriority Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B M N R T X Y : Region α} {p q x y z : α} {e h d : Event α}

def ProperRows (F : Region α → Prop) := ∀ D, F D → ∃ x, ¬ D x

def Atom (F : Region α → Prop) (p : α) (A : Region α) :=
  Depth F A 4 ∧ ∃ x, p ≠ x ∧ A = pair F p x

def Select (F : Region α → Prop) (p : α) (r : Region α → α) :=
  ∀ A, Atom F p A → p ≠ r A ∧ A = pair F p (r A)

variable {r : Region α → α}

theorem Atom.vertex (a : Atom F p A) : Vertex F A := by
  obtain ⟨x,ne,eq⟩ := a.2
  exact ⟨a.1,p,x,ne,eq⟩

theorem Atom.includes (a : Atom F p A) : A p := by
  obtain ⟨x,_,eq⟩ := a.2
  rw [eq]
  exact H7Exchange.left F p x

theorem select (F : Region α → Prop) (p : α) : ∃ r, Select F p r := by
  let r : Region α → α := fun A =>
    if a : Atom F p A then Classical.choose a.2 else p
  refine ⟨r,?_⟩
  intro A a
  simp only [r,dite_eq_left a]
  exact Classical.choose_spec a.2

theorem atom_of_outside (c : Counts F L) (deep : Depth F (sing F p) 3)
    (out : ¬ sing F p x) : Atom F p (pair F p x) := by
  have ne : p ≠ x := fun e => out (e ▸ single_self F p)
  have ft := c.pair ne
  exact ⟨Depth.next deep ft ⟨force ft (H7Exchange.left _ _ _),fun e =>
    out (e.symm ▸ H7Exchange.right F p x)⟩,x,ne,rfl⟩

theorem top_of_debt (hc : ClosedWhenGood F) (cap : Cap F 6)
    (a : Atom F p A) (debt : Debt F A M) : Depth F M 6 := by
  obtain ⟨x,y,m⟩ := debt_pair hc cap a.vertex debt
  exact depth_of_minimum F hc a.1 debt.upper m

theorem misses_deep (c : Counts F L) (pc : PairCap F 4) (deep : Depth F (sing F p) 3)
    (a : Atom F p A) (debt : Debt F A M) (m : Minimum F A M [x,y]) :
    ¬ pair F x y p := by
  intro rp
  have ne : x ≠ y := by simpa using minimum_nodup F c.good debt.upper m
  have sub := force (depth_closed F a.1) a.includes
  have out : ¬ sing F p x := fun h =>
    minimum_outside F c.good (depth_closed F a.1) debt.upper m _ (by simp) (sub _ h)
  have d4 := (atom_of_outside c deep out).1
  have fr := c.pair ne
  have eq := saturation pc d4 ne fr (pair_le fr rp (H7Exchange.left _ _ _))
  have j := joint_pair debt.upper m
  have mx := j.right x (H7Exchange.left _ _ _)
  have fs := step_closed c.good debt.upper j.left mx
  have low := step_incl F A x
  have incl : Incl (pair F x y) (step F A x) := by
    rw [← eq]
    exact pair_le fs (low _ a.includes) (added _ _ _)
  exact debt.not_one x mx (incl_antisymm (step_le debt.upper j.left mx)
    (j.least _ fs low incl))

def HighAt (F : Region α → Prop) (p : α) (e : Event α) :=
  Atom F p e.1 ∧ F e.2 ∧ Incl e.1 e.2
def LowAt (F : Region α → Prop) (p : α) (r : Region α → α) (h : Event α) :=
  Atom F p h.1 ∧ F h.2 ∧ ¬ h.2 p ∧ ¬ h.2 (r h.1)

structure SpareAt (F : Region α → Prop) (p : α) (r : Region α → α)
    (e h : Event α) : Prop where
  atom : Atom F p e.1
  debt : Debt F e.1 e.2
  blocked : Blocked F e.1 e.2 p (r e.1)
  recovers : step F h.2 p = e.2
  foreign : ∀ M, ¬ Joint F h.1 h.2 M

def Ticket (F : Region α → Prop) (p : α) (r : Region α → α) (e h : Event α) :=
  Ordinary F e h ∨ SpareAt F p r e h

theorem unique (c : Counts F L) (pc : PairCap F 4) (cap : Cap F 6)
    (sel : Select F p r) (a : Ticket F p r e h) (b : Ticket F p r d h) : e = d := by
  rcases a with a|a <;> rcases b with b|b
  · exact ordinary_unique a b
  · exact False.elim (b.foreign _ a.2.1)
  · exact False.elim (a.foreign _ b.2.1)
  · have tar := a.recovers.symm.trans b.recovers
    have ea := (sel _ a.atom).2
    have eb := (sel _ b.atom).2
    have da : Debt F e.1 d.2 := tar ▸ a.debt
    exact Prod.ext (shared_unique c.good cap pc ea eb a.atom.1 b.atom.1 da b.debt
      (sel _ b.atom).1 b.blocked) tar

theorem spare (c : Counts F L) (pc : PairCap F 4) (cap : Cap F 6)
    (proper : ProperRows F) (sel : Select F p r) (deep : Depth F (sing F p) 3)
    (a : Atom F p A) (debt : Debt F A M) (m : Minimum F A M [x,y])
    (block : Blocked F A M p (r A)) :
    ∃ h, LowAt F p r h ∧ ActiveKey h ∧ Ticket F p r (A,M) h := by
  have miss := misses_deep c pc deep a debt m
  have hit := (block _ _ m).resolve_left miss
  have b := joint_pair debt.upper m
  have mp := b.left _ a.includes
  have fr := c.good _ ⟨M,debt.upper,(cl_le_iff _ debt.upper).mp b.right⟩
  have stepM := step_le debt.upper b.right mp
  have fs := step_closed c.good debt.upper b.right mp
  have recover : step F (pair F x y) p = M := by
    have left : Incl A (step F (pair F x y) p) := by
      have t := pair_le fs (added F (pair F x y) p) (step_incl F _ p _ hit)
      rw [← (sel _ a).2] at t
      exact t
    exact incl_antisymm stepM (b.least _ fs left (step_incl F _ _))
  obtain ⟨z,out⟩ := proper M debt.upper
  have outsideP : ¬ sing F p z := fun h => out (force debt.upper mp _ h)
  have atom := atom_of_outside c deep outsideP
  have rt : ¬ M (r (pair F p z)) := by
    intro present
    have sub := pair_le debt.upper mp present
    rw [← (sel _ atom).2] at sub
    exact out (sub _ (H7Exchange.right _ _ _))
  have ns : ¬ pair F x y (r (pair F p z)) := fun t => rt (b.right _ t)
  have max := top_of_debt c.good cap a debt
  have noJoint (D : Region α) (fd : F D) (td : Incl (pair F p z) D)
      (rd : Incl (pair F x y) D) : False := by
    have md := step_le fd rd (td _ (H7Exchange.left _ _ _))
    rw [recover] at md
    have ne : M ≠ D := fun eq => out (eq.symm ▸ td _ (H7Exchange.right _ _ _))
    exact Nat.not_succ_le_self 6 (cap _ _ (Depth.next max fd ⟨md,ne⟩))
  exact ⟨(pair F p z,pair F x y),⟨atom,fr,miss,ns⟩,
    Or.inr (noJoint _ (depth_closed F atom.1) (incl_refl _)),
    Or.inr ⟨a,debt,block,recover,fun D j => noJoint D j.real j.left j.right⟩⟩

theorem external_sing (c : Counts F L) (pc : PairCap F 4)
    (a : Atom F p A) (eq : A = pair F x y) (out : ¬ A z) : ¬ sing F z x := by
  intro hit
  have ay : A y := eq.symm ▸ H7Exchange.right F x y
  have zy : z ≠ y := fun e => out (e.symm ▸ ay)
  have d := c.pair zy
  have sub := pair_le d (force d (H7Exchange.left _ _ _) _ hit) (H7Exchange.right _ _ _)
  rw [← eq] at sub
  have same := saturation pc a.1 zy d sub
  exact out (same.symm ▸ H7Exchange.left F z y)

theorem pay (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (proper : ProperRows F) (sel : Select F p r) (deep : Depth F (sing F p) 3)
    (hi : HighAt F p e) : ∃ h, LowAt F p r h ∧ ActiveKey h ∧ Ticket F p r e h := by
  obtain ⟨A,M⟩ := e
  change Atom F p A ∧ F M ∧ Incl A M at hi
  obtain ⟨a,fm,am⟩ := hi
  have c := counts f bot
  have pc := pair_cap f bot cap
  have fa := depth_closed F a.1
  by_cases eq : A = M
  · subst M
    exact ⟨(A,zero),⟨a,bot,id,id⟩,Or.inl rfl,
      Or.inl ⟨rfl,joint_zero fa,Or.inl (Or.inl rfl)⟩⟩
  by_cases one : ∃ z, step F A z = M
  · obtain ⟨z,ez⟩ := one
    have b := joint_single fm ez
    have out := b.active fa eq
    have az : ¬ A z := fun h => out (force fa h)
    have x := (sel A a).2
    exact ⟨(A,sing F z),⟨a,f.singles _,external_sing c pc a x az,
      external_sing c pc a (x.trans (flip_pair _ _ _)) az⟩,Or.inr out,
      Or.inl ⟨rfl,b,Or.inl (Or.inr ⟨z,rfl⟩)⟩⟩
  have debt : Debt F A M := ⟨fm,⟨am,eq⟩,fun t _ h => one ⟨t,h⟩⟩
  by_cases block : Blocked F A M p (r A)
  · obtain ⟨x,y,m⟩ := debt_pair c.good cap a.vertex debt
    exact spare c pc cap proper sel deep a debt m block
  have direct : ∃ x y, Minimum F A M [x,y] ∧ ¬ pair F x y p ∧ ¬ pair F x y (r A) := by
    apply Classical.byContradiction
    intro n
    apply block
    intro x y m
    exact Or.inr (Classical.byContradiction (fun nq =>
      n ⟨x,y,m,misses_deep c pc deep a debt m,nq⟩))
  obtain ⟨x,y,m,np,nq⟩ := direct
  have j := joint_pair fm m
  have fr := c.good _ ⟨M,fm,(cl_le_iff _ fm).mp j.right⟩
  exact ⟨(A,pair F x y),⟨a,fr,np,nq⟩,Or.inr (j.active fa eq),Or.inl ⟨rfl,j,Or.inr debt⟩⟩

def atoms (F : Region α → Prop) (p : α) (L : List (Region α)) :=
  L.filter (fun A => decide (Atom F p A))
def upper (F : Region α → Prop) (p : α) (r : Region α → α) (L : List (Region α)) :=
  gather (atoms F p L) (fun A => up L p (r A))
def lower (F : Region α → Prop) (p : α) (r : Region α → α) (L : List (Region α)) :=
  gather (atoms F p L) (fun A => low L p (r A))

theorem atom_mem (f : Family F L) : A ∈ atoms F p L ↔ Atom F p A :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,fun h =>
    List.mem_filter.mpr ⟨(f.exactRows _).mpr (depth_closed F h.1),decide_eq_true h⟩⟩

theorem upper_mem (f : Family F L) (bot : F zero) (sel : Select F p r)
    (m : e ∈ upper F p r L) : HighAt F p e := by
  obtain ⟨v,e'⟩ := mem_gather.mp m
  have a := (atom_mem f).mp v
  obtain ⟨fd,px,qx⟩ := (mem_up (counts f bot)).mp e'
  have low := pair_le fd px qx
  rw [← (sel _ a).2] at low
  exact ⟨a,fd,low⟩

theorem lower_mem (f : Family F L) (bot : F zero) (m : LowAt F p r h) :
    h ∈ lower F p r L :=
  mem_gather.mpr ⟨(atom_mem f).mpr m.1,(mem_low (counts f bot)).mpr m.2⟩

theorem upper_nd (f : Family F L) (p : α) (r : Region α → α) :
    (upper F p r L).Nodup := by
  have nd : (atoms F p L).Nodup := f.nd.sublist List.filter_sublist
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    have h : (up L p (r a)).Nodup := f.nd.sublist List.filter_sublist
    exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) h
  · apply List.Pairwise.imp _ nd
    intro a b ne x mx y my eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp my
    exact ne (congrArg Prod.fst eq)

theorem balanced (f : Family F L) (bot : F zero) (sel : Select F p r) :
    (lower F p r L).length ≤ (upper F p r L).length := by
  have aux (I : List (Region α)) (v : ∀ A ∈ I, Atom F p A) :
      (gather I (fun A => low L p (r A))).length ≤
      (gather I (fun A => up L p (r A))).length := by
    induction I with
    | nil => exact Nat.le_refl _
    | cons A I ih =>
      have h := (counts f bot).balance _ _ (sel A (v A (by simp))).1
      have t := ih (fun y m => v y (List.mem_cons_of_mem _ m))
      simp only [gather,List.flatMap_cons,List.length_append,List.length_map] at *
      exact Nat.add_le_add h t
  exact aux _ (fun A m => (atom_mem f).mp m)

theorem spare_row (f : Family F L) (bot : F zero) (proper : ProperRows F)
    (sel : Select F p r) (deep : Depth F (sing F p) 3) :
    ∃ h, LowAt F p r h ∧ ¬ ActiveKey h := by
  have c := counts f bot
  obtain ⟨z,out⟩ := proper _ (f.singles p)
  have a := atom_of_outside c deep out
  obtain ⟨D,B,_,fb,_,db,bl⟩ := chain3 deep (by decide)
  have np : ¬ B p := fun q => bl.2 (incl_antisymm bl.1 (force fb q))
  have nq : ¬ B (r (pair F p z)) := by
    intro q
    have low := pair_le (f.singles p) (single_self _ _) (bl.1 _ q)
    rw [← (sel _ a).2] at low
    exact out (low _ (H7Exchange.right _ _ _))
  obtain ⟨x,bx,_⟩ := outside db
  have nz : B ≠ zero := fun e => (show zero x from e ▸ bx)
  have sub := incl_trans bl.1 (force (depth_closed F a.1) a.includes)
  exact ⟨(pair F p z,B),⟨a,fb,np,nq⟩,fun h => h.elim nz (fun n => n sub)⟩

/-- No point, terminal or not, may have singleton-closure depth three.
There is no prior hypothesis of separation, collisions or star structure. -/
theorem shallow (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (proper : ProperRows F) (p : α) : ¬ Depth F (sing F p) 3 := by
  intro deep
  obtain ⟨r,sel⟩ := select F p
  obtain ⟨h,lo,unused⟩ := spare_row f bot proper sel deep
  have seen := lower_mem f bot lo
  have pos := List.length_pos_iff_exists_mem.mpr ⟨h,seen⟩
  have give : ∀ e ∈ upper F p r L, ∃ y ∈ (lower F p r L).erase h, Ticket F p r e y := by
    intro e m
    obtain ⟨y,low,active,t⟩ := pay f bot cap proper sel deep (upper_mem f bot sel m)
    have ne : y ≠ h := fun eq => unused (eq ▸ active)
    exact ⟨y,(List.mem_erase_of_ne ne).mpr (lower_mem f bot low),t⟩
  have hard := charge (Ticket F p r) (upper F p r L) ((lower F p r L).erase h)
    (fun _ _ _ _ _ => unique (counts f bot) (pair_cap f bot cap) cap sel)
    (upper_nd f p r) give
  rw [List.length_erase_of_mem seen] at hard
  have := balanced f bot sel
  omega

#print axioms misses_deep
#print axioms spare
#print axioms pay
#print axioms shallow
end
end H7DeepSlice
