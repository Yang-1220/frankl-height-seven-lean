import H7PetalFinal

/-! Fresh pure slot lemma. The representative functions are arbitrary
fixed point-pair generators. A pre-existing assignment need only list
actual occupied records (T,A,M) for THIS fixed flower and use each source-
target event at most once; no counting or injection is assumed. -/
namespace H7PetalSlots
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel
open H7TripleBridge Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {M A R T N D U V : Region α} {L K : List (Region α)} {G : List α}
variable {p a i j t : α}

abbrev Rep (α : Type u) := Region α → α × α
abbrev Served (α : Type u) := Region α → Region α → Region α → Prop
variable {r : Rep α} {E : Served α}

def Vertex (F : Region α → Prop) (T : Region α) :=
  Depth F T 4 ∧ ∃ b c, b ≠ c ∧ T = pair F b c
def Fixed (F : Region α → Prop) (r : Rep α) :=
  ∀ T, Vertex F T → T = pair F (r T).1 (r T).2

structure Slot (F : Region α → Prop) (r : Rep α) (R T : Region α) : Prop where
  vertex : Vertex F T
  left : ¬ R (r T).1
  right : ¬ R (r T).2
  missing : ¬ Incl R T
  joint : ∃ z, R z ∧ F (step F T z) ∧ Incl R (step F T z) ∧
     Minimum F T (step F T z) [z]

structure Menu (F : Region α → Prop) (p a i j : α) (E : Served α) : Prop where
  real : ∀ T A M, E T A M → ∃ q, ¬ pair F i j q ∧ A = pair F q a ∧
    M = step F (pair F i j) q ∧ Depth F A 4 ∧ ¬ A i ∧ ¬ A j
  once : ∀ T V A M, E T A M → E V A M → T = V
  unpaid : ∀ T, ¬ E T (pair F p a) (step F (pair F i j) p)

def Vacant (F : Region α → Prop) (r : Rep α) (R : Region α) (E : Served α) :=
  ∃ T, Slot F r R T ∧ ∀ A M, ¬ E T A M

structure Double (F : Region α → Prop) (s : Schedule α) (p a i j : α) (U : Region α) : Prop where
  live : Active F s (labels [p,a,i,j]) (labels [a,i,j]) U
  nop : ¬ cl F U p
  core : cl F U a
  side : cl F U i ∨ cl F U j
  sep : ¬ (cl F U i ∧ cl F U j)
  vertex : Vertex F (cl F U)

def Hit (F : Region α → Prop) (R U : Region α) (t : α) :=
  cl F U t ∧ Incl (cl F U) (step F R t)

def Held (F : Region α → Prop) (E : Served α) (a i j : α) (U : Region α) (t : α) :=
  E (cl F U) (pair F t a) (step F (pair F i j) t) ∧
    Depth F (pair F t a) 4 ∧ ¬ pair F t a i ∧ ¬ pair F t a j

def Ticket (F : Region α → Prop) (E : Served α) (a i j : α) (U : Region α) (t : α) :=
  Hit F (pair F i j) U t ∨ Held F E a i j U t

theorem anchor_at (closed : ClosedWhenGood F) (d : Double F s p a i j U) :
    F (anchor F (labels [a,i,j]) U) ∧
    Incl (cl F U) (anchor F (labels [a,i,j]) U) ∧
    Incl (pair F i j) (anchor F (labels [a,i,j]) U) := by
  obtain ⟨st⟩ := d.live
  have fd := st.closed closed
  have letters : Incl (labels [a,i,j]) (anchor F (labels [a,i,j]) U) :=
    fun z h => extensive F _ _ (Or.inl h)
  have inputs : Incl U (anchor F (labels [a,i,j]) U) :=
    fun z h => extensive F _ _ (Or.inr h)
  exact ⟨fd,(cl_le_iff _ fd).mpr inputs,
    pair_le fd (letters _ (by simp [labels])) (letters _ (by simp [labels]))⟩

theorem fixed_anchor (closed : ClosedWhenGood F) (core : pair F i j a)
    (d : Double F s p a i j U) (h : Hit F (pair F i j) U t) :
    anchor F (labels [a,i,j]) U = step F (pair F i j) t := by
  obtain ⟨fd,sub,fl⟩ := anchor_at closed d
  have tt := sub _ h.1
  have fs := step_closed closed fd fl tt
  have letters : Incl (labels [a,i,j]) (pair F i j) := by
    simp [Incl,labels,core,H7Exchange.left,H7Exchange.right]
  apply incl_antisymm _ (step_le fd fl tt)
  apply (cl_le_iff _ fs).mpr
  exact fun z hz => hz.elim (fun l => step_incl F _ _ _ (letters _ l))
    (fun u => h.2 _ (extensive F _ _ u))

theorem same_vertex (closed : ClosedWhenGood F) (d : Double F s p a i j U)
    (e : Double F s p a i j V) (q : cl F U = cl F V) : U = V := by
  have one {X Y : Region α} (act : Double F s p a i j Y) (eq : cl F X = cl F Y) :
      Incl (anchor F (labels [a,i,j]) X) (anchor F (labels [a,i,j]) Y) := by
    obtain ⟨fd,sub,_⟩ := anchor_at closed act
    rw [← eq] at sub
    apply (cl_le_iff _ fd).mpr
    exact fun z hz => hz.elim (fun l => extensive F _ _ (Or.inl l))
      (fun u => sub _ (extensive F _ _ u))
  obtain ⟨g⟩ := d.live
  obtain ⟨h⟩ := e.live
  exact signature_eq g h (incl_antisymm (one e q) (one d q.symm))

theorem hit_not_held (pc : PairCap F 4) (d : Double F s p a i j U)
    (hit : Hit F (pair F i j) U t) (held : Held F E a i j V t) : False := by
  obtain ⟨_,da,ni,nj⟩ := held
  obtain ⟨dep,b,c,bc,eq⟩ := d.vertex
  have ft := depth_closed F dep
  have sub := pair_le ft hit.1 d.core
  have same : pair F t a = cl F U := by
    rw [eq] at sub ft ⊢
    exact saturation pc da bc ft sub
  rw [same] at ni nj
  exact d.side.elim ni nj

theorem ticket_unique (closed : ClosedWhenGood F) (pc : PairCap F 4)
    (core : pair F i j a) (menu : Menu F p a i j E)
    (d : Double F s p a i j U) (e : Double F s p a i j V)
    (x : Ticket F E a i j U t) (y : Ticket F E a i j V t) : U = V := by
  rcases x with x|x <;> rcases y with y|y
  · obtain ⟨g⟩ := d.live
    obtain ⟨h⟩ := e.live
    exact signature_eq g h ((fixed_anchor closed core d x).trans (fixed_anchor closed core e y).symm)
  · exact False.elim (hit_not_held pc d x y)
  · exact False.elim (hit_not_held pc e y x)
  · exact same_vertex closed d e (menu.once _ _ _ _ x.1 y.1)

theorem joint_at (closed : ClosedWhenGood F) (d : Double F s p a i j U) :
    ∃ z, pair F i j z ∧ F (step F (cl F U) z) ∧ Incl (pair F i j) (step F (cl F U) z) ∧
     Minimum F (cl F U) (step F (cl F U) z) [z] := by
  obtain ⟨fd,sub,fl⟩ := anchor_at closed d
  have one {z : α} (rz : pair F i j z) (nz : ¬ cl F U z)
      (xi : step F (cl F U) z i) (xj : step F (cl F U) z j) :
      F (step F (cl F U) z) ∧ Incl (pair F i j) (step F (cl F U) z) ∧
         Minimum F (cl F U) (step F (cl F U) z) [z] := by
    have fs := step_closed closed fd sub (fl z rz)
    refine ⟨fs,pair_le fs xi xj,rfl,?_⟩
    intro J eq
    cases J with
    | nil =>
      change cl F U = step F (cl F U) z at eq
      exact False.elim (nz (eq.symm ▸ added _ _ _))
    | cons b J => simp
  rcases d.side with a|a
  · have r := H7Exchange.right F i j
    exact ⟨j,r,one r (fun h => d.sep ⟨a,h⟩) (step_incl F _ _ _ a) (added _ _ _)⟩
  · have r := H7Exchange.left F i j
    exact ⟨i,r,one r (fun h => d.sep ⟨h,a⟩) (added _ _ _) (step_incl F _ _ _ a)⟩

theorem hit_of_rep (closed : ClosedWhenGood F) (pc : PairCap F 4)
    (fr : F (pair F i j)) (ij : i ≠ j) (d : Double F s p a i j U)
    {b c : α} (gen : cl F U = pair F b c) (hit : pair F i j b) :
    ¬ pair F i j c ∧ c ≠ p ∧ Hit F (pair F i j) U c := by
  have tc : cl F U c := gen.symm ▸ H7Exchange.right _ _ _
  have nc : ¬ pair F i j c := by
    intro z
    have sub : Incl (cl F U) (pair F i j) := by rw [gen]; exact pair_le fr hit z
    have eq := saturation pc d.vertex.1 ij fr sub
    exact d.sep ⟨eq.symm ▸ H7Exchange.left _ _ _,eq.symm ▸ H7Exchange.right _ _ _⟩
  obtain ⟨fd,sub,fl⟩ := anchor_at closed d
  have fs := step_closed closed fd fl (sub _ tc)
  refine ⟨nc,fun e => d.nop (e ▸ tc),tc,?_⟩
  rw [gen]
  exact pair_le fs (step_incl F _ _ _ hit) (added _ _ _)

theorem ticket_if_full (closed : ClosedWhenGood F) (pc : PairCap F 4)
    (fr : F (pair F i j)) (ij : i ≠ j) (d : Double F s p a i j U)
    (fixed : Fixed F r) (menu : Menu F p a i j E) (full : ¬ Vacant F r (pair F i j) E) :
    ∃ t, ¬ pair F i j t ∧ t ≠ p ∧ Ticket F E a i j U t := by
  have gen := fixed _ d.vertex
  by_cases x : pair F i j (r (cl F U)).1
  · obtain ⟨out,ne,z⟩ := hit_of_rep closed pc fr ij d gen x
    exact ⟨_,out,ne,Or.inl z⟩
  by_cases y : pair F i j (r (cl F U)).2
  · have gen' := gen.trans (flip_pair _ _ _)
    obtain ⟨out,ne,z⟩ := hit_of_rep closed pc fr ij d gen' y
    exact ⟨_,out,ne,Or.inl z⟩
  have miss : ¬ Incl (pair F i j) (cl F U) := fun sub =>
    d.sep ⟨sub _ (H7Exchange.left _ _ _),sub _ (H7Exchange.right _ _ _)⟩
  have slot : Slot F r (pair F i j) (cl F U) := ⟨d.vertex,x,y,miss,joint_at closed d⟩
  have occ : ∃ A M, E (cl F U) A M := Classical.byContradiction
    (fun n => full ⟨_,slot,fun a m h => n ⟨a,m,h⟩⟩)
  obtain ⟨A,M,z⟩ := occ
  obtain ⟨q,out,rfl,rfl,dep,ni,nj⟩ := menu.real _ _ _ z
  have ne : q ≠ p := by
    intro e
    subst q
    exact menu.unpaid _ z
  exact ⟨q,out,ne,Or.inr ⟨z,dep,ni,nj⟩⟩

theorem charge_between {β : Type u} (P : β → α → Prop) (X : List β) (Y : List α)
    (unique : ∀ i j s, i ∈ X → j ∈ X → P i s → P j s → i = j)
    (nd : X.Nodup) (pay : ∀ i ∈ X, ∃ s ∈ Y, P i s) : X.length ≤ Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons i X ih =>
    obtain ⟨s,sy,rs⟩ := pay i (by simp)
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have ex : ∀ j ∈ X, ∃ t ∈ Y.erase s, P j t := by
      intro j hj
      obtain ⟨t,ty,rt⟩ := pay j (List.mem_cons_of_mem _ hj)
      have e : t ≠ s := by
        intro eq
        subst t
        have ji := unique j i s (List.mem_cons_of_mem _ hj) (by simp) rt rs
        exact out (ji ▸ hj)
      exact ⟨t,(List.mem_erase_of_ne e).mpr ty,rt⟩
    have bound := ih (Y.erase s) (fun j k w hj hk =>
      unique j k w (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ hk)) nd' ex
    rw [List.length_erase_of_mem sy] at bound
    have := List.length_pos_iff_exists_mem.mpr ⟨s,sy⟩
    simp only [List.length_cons]
    omega

theorem fresh_of_many (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (b : Base F M p a i j)
    (fixed : Fixed F r) (menu : Menu F p a i j E) (nk : K.Nodup)
    (big : G.length ≤ K.length + 3) (rows : ∀ U ∈ K, Double F s p a i j U) :
    Vacant F r (pair F i j) E := by
  apply Classical.byContradiction
  intro full
  have ij : i ≠ j := fun h => (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp b.nd).2).2).1 (by simp [h])
  have c := counts f bot
  have pc := pair_cap f bot cap
  let Z := G.filter (fun t => decide (¬ pair F i j t ∧ t ≠ p))
  have nz : Z.Nodup := ng.sublist List.filter_sublist
  have dis : ([p,a,i,j] ++ Z).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨b.nd,nz,?_⟩
    intro x hx t mem eq
    subst t
    have z : ¬ pair F i j x ∧ x ≠ p := of_decide_eq_true (List.mem_filter.mp mem).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact z.2 rfl
    · exact z.1 b.core
    · exact z.1 (H7Exchange.left _ _ _)
    · exact z.1 (H7Exchange.right _ _ _)
  have bound := dis.length_le_of_subset (l₂:=G) (fun x _ => all x)
  have pay : ∀ U ∈ K, ∃ z ∈ Z, Ticket F E a i j U z := by
    intro U h
    obtain ⟨z,out,ne,t⟩ := ticket_if_full c.good pc (c.pair ij) ij (rows _ h) fixed menu full
    exact ⟨z,List.mem_filter.mpr ⟨all z,decide_eq_true ⟨out,ne⟩⟩,t⟩
  have enough := charge_between (Ticket F E a i j) K Z
    (fun _ _ _ m n => ticket_unique c.good pc b.core menu (rows _ m) (rows _ n)) nk pay
  simp only [List.length_append,List.length_cons,List.length_nil] at bound
  omega

#print axioms fixed_anchor
#print axioms same_vertex
#print axioms ticket_unique
#print axioms joint_at
#print axioms ticket_if_full
#print axioms fresh_of_many
end
end H7PetalSlots
