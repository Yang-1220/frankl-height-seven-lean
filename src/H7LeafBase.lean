import H7OrderedMargins
/-!
R19. The arbitrary-leaf reduction over actual ordered omission rows.
No bound on the ground size or on the number of leaves. The only rank
hypotheses here are the original pair cap three and the row cap six.
-/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The interface is deliberately on actual rows, not their terminal images. -/
structure System (F : Region α → Prop) (L : List (Region α)) (G : List α) : Prop where
  family : Family F L
  bot : F zero
  stars : Stars F
  cap : Cap F 6
  pc : PairCap F 3
  ng : G.Nodup
  all : ∀ x, x ∈ G

/-- Extra point in a singleton closure. Terminality follows from stars. -/
def Leaf (F : Region α → Prop) (p : α) := ∃ b, b ≠ p ∧ sing F p b

theorem off_add (L : List (Region α)) (x : α) :
    off L x + (containing L x).length = L.length := by
  induction L with
  | nil => simp [off,containing]
  | cons D L ih =>
    unfold off containing at *
    by_cases dx : D x <;> simp [dx] at * <;> omega

theorem System.counts (c : System F L G) : Counts F L := by
  refine ⟨c.family.exactRows,c.family.nd,c.bot,c.family.meets,?_⟩
  intro x y _
  have := pair_identity L x y
  have h := c.family.weak x
  have k := c.family.weak y
  have u := off_add L x
  have v := off_add L y
  omega

theorem System.good (c : System F L G) : ClosedWhenGood F := c.counts.good

theorem term (c : System F L G) (lp : Leaf F p) : Terminal F p := by
  obtain ⟨b,ne,hb⟩ := lp
  exact c.stars p b hb ne

theorem d_one (c : System F L G) (x : α) : Depth F (sing F x) 1 :=
  Depth.next (Depth.base c.bot) (c.family.singles x)
    ⟨fun _ h => False.elim h,fun h => (show ¬ zero x from id) (h.symm ▸ single_self F x)⟩

theorem d_leaf (c : System F L G) (lp : Leaf F p) : Depth F (sing F p) 2 := by
  have tp := term c lp
  obtain ⟨b,ne,hb⟩ := lp
  exact Depth.next (d_one c b) (c.family.singles p)
    ⟨force (c.family.singles p) hb,fun e => ne (tp b (e.symm ▸ single_self F p)).symm⟩

theorem d_pair (c : System F L G) (lp : Leaf F p) (out : ¬ sing F p x) :
    Depth F (pair F p x) 3 := by
  have ne : p ≠ x := fun e => out (e ▸ single_self F p)
  have fx := c.counts.pair ne
  exact Depth.next (d_leaf c lp) fx
    ⟨force fx (left F p x),fun e => out (e.symm ▸ right F p x)⟩

theorem successor (c : System F L G) (x : α) :
    ∃ t, Terminal F t ∧ sing F t x := by
  by_cases tx : Terminal F x
  · exact ⟨x,tx,single_self F x⟩
  unfold Terminal at tx
  obtain ⟨t,bad⟩ := Classical.not_forall.mp tx
  have h : sing F t x := Classical.byContradiction fun n => bad (fun k => False.elim (n k))
  have ne : x ≠ t := fun e => bad (fun _ => e)
  exact ⟨t,c.stars _ _ h ne,h⟩

/-- A label outside the leaf closure has exactly the status of any successor
on every row through p, even if other leaves are present. -/
theorem replace (c : System F L G) (lp : Leaf F p) (out : ¬ sing F p x)
    (suc : sing F y x) (ft : F T) (tp : T p) : T x ↔ T y := by
  have ne : p ≠ y := fun e => out (e.symm ▸ suc)
  have fy := c.counts.pair ne
  have eq := saturation c.pc (d_pair c lp out) ne fy
    (pair_le fy (left F p y) (force fy (right F p y) x suc))
  exact ⟨fun hx => pair_le ft tp hx y (eq.symm ▸ right F p y),fun hy => force ft hy _ suc⟩

structure Independent (F : Region α → Prop) (p : α) (J : List α) : Prop where
  nd : J.Nodup
  on : ∃ T, F T ∧ T p ∧ ∀ x ∈ J, T x
  off : OffRows F (sing F p) J

def Forced (F : Region α → Prop) (p : α) (J : List α) : Prop :=
  Independent F p J ∧ cl F (labels J) p

theorem map_nd {f : α → α} (nd : J.Nodup)
    (inj : ∀ x ∈ J, ∀ y ∈ J, f x = f y → x = y) : (J.map f).Nodup := by
  induction J with
  | nil => simp
  | cons x J ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih tail (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro hh
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hh
    exact out ((inj y (by simp [hy]) x (by simp) eq) ▸ hy)

/-- Replacements preserve both independence and forcing; they need not
have appeared in the original layer or in any particular order. -/
theorem terminalize (c : System F L G) (lp : Leaf F p) (f : Forced F p J) :
    ∃ I : List α, I.length = J.length ∧ (∀ t ∈ I, Terminal F t) ∧ Forced F p I := by
  let g : α → α := fun x => Classical.choose (successor c x)
  have prop : ∀ x, Terminal F (g x) ∧ sing F (g x) x :=
    fun x => Classical.choose_spec (successor c x)
  have same : ∀ x ∈ J, ∀ T, F T → T p → (T x ↔ T (g x)) :=
    fun x hx _ ft tp => replace c lp (f.1.off.out hx) (prop x).2 ft tp
  have inj : ∀ x ∈ J, ∀ y ∈ J, g x = g y → x = y := by
    intro x hx y hy eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨T,ft,h,np,rest⟩ := f.1.off x hx
    have tp := h p (single_self F p)
    exact np ((same x hx T ft tp).mpr
      (eq.symm ▸ (same y hy T ft tp).mp (rest y hy (Ne.symm ne))))
  refine ⟨J.map g,List.length_map g,?_,⟨map_nd f.1.nd inj,?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact (prop x).1
  · obtain ⟨T,ft,tp,on⟩ := f.1.on
    refine ⟨T,ft,tp,?_⟩
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact (same x hx T ft tp).mp (on x hx)
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨T,ft,h,no,rest⟩ := f.1.off x hx
    have tp := h p (single_self F p)
    refine ⟨T,ft,h,fun yes => no ((same x hx T ft tp).mpr yes),?_⟩
    intro u hu ne
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    exact (same y hy T ft tp).mp (rest y hy (fun e => ne (congrArg g e)))
  · intro T ft on
    apply f.2 T ft
    intro x hx
    exact force ft (on (g x) (List.mem_map.mpr ⟨x,hx,rfl⟩)) x (prop x).2


theorem depth_mono (d : Depth F A r) (ft : F T) (at' : Incl A T) :
    Depth F T r := by
  by_cases eq : A=T
  · exact eq ▸ d
  · exact shorten (Depth.next d ft ⟨at',eq⟩) (by omega)

theorem rise (d : Depth F A r) (ft : F T) (at' : Incl A T) (o : ¬ A x) (h : T x) :
    Depth F T (r+1) :=
  Depth.next d ft ⟨at',fun e => o (e.symm ▸ h)⟩

theorem depth_over (c : System F L G) (nd : J.Nodup)
    (act : Active F s S W (labels J)) (sub : Incl V W) (d : Depth F (cl F V) r)
    (ft : F T) (inV : Incl V T) (on : ∀ x ∈ J, T x) :
    Depth F T (r + J.length) := by
  obtain ⟨g⟩ := act
  have off : OffRows F V J := by
    intro x hx
    obtain ⟨N,fn,wn,no,others⟩ := g.branches.off x hx
    exact ⟨N,fn,incl_trans sub wn,no,others⟩
  have q := depth_grow c.good d ft ((cl_le_iff F ft).mpr inV) on off.lift nd
  exact depth_mono q.1 ft q.2

theorem active_bound (c : System F L G) (nd : J.Nodup)
    (act : Active F s S W (labels J)) (sub : Incl V W) (d : Depth F (cl F V) r) :
    r + J.length ≤ 6 := by
  have g := Classical.choice act
  obtain ⟨T,ft,eq,on⟩ := g.branches.allOn
  have inc : Incl W T := by rw [←eq]; exact fun _ h => h.2
  exact c.cap _ _ (depth_over c nd act sub d ft (incl_trans sub inc) on)

theorem incl_one : Incl (labels [x]) W ↔ W x := by
  constructor
  · exact fun i => i x (by simp [labels])
  · intro wx y hy
    have eq : y=x := by simpa [labels] using hy
    exact eq.symm ▸ wx

theorem coords (c : System F L G) (U : Region α) :
    ∃ J : List α, J.Nodup ∧ U = labels J := by
  refine ⟨G.filter (fun x => decide (U x)),c.ng.sublist List.filter_sublist,?_⟩
  funext x
  simp [labels,c.all x]

theorem min_double (c : System F L G) (ne : i ≠ j)
    (act : Active F s S W (labels [i,j])) (sub : Incl V W)
    (d : Depth F (cl F V) r) (inPair : Incl V (pair F i j)) : r ≤ 1 := by
  have q := depth_over c (by simp [ne] : [i,j].Nodup) act sub d (c.counts.pair ne)
    inPair (fun t ht => extensive F (labels [i,j]) t ht)
  have h := c.pc i j ne (c.counts.pair ne) _ q
  simp only [List.length_cons,List.length_nil] at h
  omega

theorem subset_retained (act : Active F s S W U) : Incl W S := by
  obtain ⟨g⟩ := act
  intro x hx
  have hx' : proj S (g.run ones) x := (g.trace ones).symm ▸ hx
  exact hx'.1

theorem exterior (fst : First F s S) (act : Active F s S W U)
    (ux : U x) : ¬ S x :=
  (fst.1 x).mp ((Classical.choice act).inside x ux)

theorem leaf_double (c : System F L G) (lp : Leaf F p)
    (ne : i ≠ j) (act : Active F s S W (labels [i,j])) (wp : W p) :
    ¬ pair F i j p := by
  intro hit
  have h := min_double c ne act (incl_one.mpr wp) (d_leaf c lp) (incl_one.mpr hit)
  omega

theorem singleton_trace (c : System F L G)
    (terms : ∀ x, S x → Terminal F x) (sx : S x) :
    Active F s S (labels [x]) zero := by
  apply empty_index.mpr
  refine ⟨sing F x,c.family.singles x,?_⟩
  apply incl_antisymm
  · intro y hy
    have eq := terms y hy.1 x hy.2
    simp [labels,eq]
  · exact (incl_one (W:=proj S (sing F x)) (x:=x)).mpr ⟨sx,single_self F x⟩

#print axioms terminalize
#print axioms active_bound
#print axioms min_double
end
end H7Leaf

