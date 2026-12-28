import H7PureDispatch

/-! R19. Terminal lifts for general four-letter production.
No upper bound on the cardinality or assumption of an internal-transfer
failure. In particular, a strict lift may lie in the target. -/
namespace H7Mixed
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel
open H7FourBase H7FourProduce H7TripleBridge H7PetalSlots Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {D E U V M A T : Region α} {H L K : List (Region α)} {P : List (Token α)}
variable {G J : List α} {p a i j x y z b c : α}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

structure Raw (F : Region α → Prop) (M : Region α) (p a i j : α) : Prop where
  nd : [p,a,i,j].Nodup
  tp : Terminal F p
  ta : Terminal F a
  unique : ∀ h r t, r ≠ h → t ≠ h → sing F h r → sing F h t → r=t
  target : F M
  depth : Depth F (pair F p a) 4
  minimum : Minimum F (pair F p a) M [i,j]
  core : pair F i j a

theorem Raw.flip (b : Raw F M p a i j) (closed : ClosedWhenGood F) :
    Raw F M p a j i := by
  have nd := b.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have nd' : [p,a,j,i].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    grind
  exact ⟨nd',b.tp,b.ta,b.unique,b.target,b.depth,flip_minimum closed
    (depth_closed F b.depth) b.target b.minimum,by rw [flip_pair F j i]; exact b.core⟩

theorem Raw.rdepth (b : Raw F M p a i j) (f : Family F L) (bot : F zero) (cap : Cap F 6) :
    Depth F (pair F i j) 3 := by
  have q := faces (counts f bot).good f.meets cap b.depth b.target b.minimum
  have nd := b.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact flower_depth f bot b.ta (by grind) (by grind) b.core (depth_closed F q.dx)
    (q.ax.1 _ (H7Exchange.right F p a)) q.xx q.xy

structure Lifted (F : Region α → Prop) (M : Region α)
    (p a i j x y : α) : Prop extends Raw F M p a i j where
  tx : Terminal F x
  ty : Terminal F y
  xi : sing F x i
  yj : sing F y j
  neq : i ≠ x
  distinct : [p,x,a,y].Nodup

theorem lifts (b : Raw F M p a i j) (f : Family F L) (stars : Stars F)
    (bot : F zero) (cap : Cap F 6) (ni : ¬ Terminal F i) :
    ∃ x y, Lifted F M p a i j x y := by
  have lt : ∃ x, sing F x i ∧ i ≠ x := by
    apply Classical.byContradiction
    intro ne
    exact ni (fun x hi => Classical.byContradiction (fun n => ne ⟨x,hi,n⟩))
  obtain ⟨x,xi,neq⟩ := lt
  have tx := stars x i xi neq
  obtain ⟨y,ty,yj⟩ := terminal_above stars j
  have q := faces (counts f bot).good f.meets cap b.depth b.target b.minimum
  have nd := b.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have fy := depth_closed F q.dy
  have fx := depth_closed F q.dx
  have notx : ¬ step F (pair F p a) j x := fun e => q.yx (force fy e _ xi)
  have noty : ¬ step F (pair F p a) i y := fun e => q.xy (force fx e _ yj)
  have xp : p ≠ x := fun e => notx (e ▸ q.ay.1 _ (H7Exchange.left F p a))
  have xa : a ≠ x := fun e => notx (e ▸ q.ay.1 _ (H7Exchange.right F p a))
  have yp : p ≠ y := fun e => noty (e ▸ q.ax.1 _ (H7Exchange.left F p a))
  have ya : a ≠ y := fun e => noty (e ▸ q.ax.1 _ (H7Exchange.right F p a))
  have jx : j ≠ x := fun e => notx (e ▸ q.yy)
  have xy : x ≠ y := fun e => (show i ≠ j by grind)
    (b.unique x i j neq jx xi (e.symm ▸ yj))
  refine ⟨x,y,b,tx,ty,xi,yj,neq,?_⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
  grind

variable (l : Lifted F M p a i j x y)

def quad (l : Lifted F M p a i j x y) : Quad α := ⟨p,x,a,y,l.distinct⟩

theorem quad_terms (l : Lifted F M p a i j x y) : ∀ t, S (quad l) t → Terminal F t := by
  intro t ht
  change t ∈ [p,x,a,y] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact l.tp
  · exact l.tx
  · exact l.ta
  · exact l.ty

theorem Lifted.old (l : Lifted F M p a i j x y) (fd : F D) (dx : D x) (dy : D y) :
    Incl (pair F i j) D :=
  pair_le fd (force fd dx _ l.xi) (force fd dy _ l.yj)

theorem Lifted.tar (l : Lifted F M p a i j x y) (f : Family F L) (bot : F zero) :
    F (pair F x y) := by
  have nd := l.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact (counts f bot).pair (by grind)

theorem Lifted.rose (l : Lifted F M p a i j x y) (f : Family F L) (bot : F zero) :
    Incl (pair F i j) (pair F x y) :=
  l.old (l.tar f bot) (H7Exchange.left _ _ _) (H7Exchange.right _ _ _)

theorem raised (f : Family F L) (bot : F zero) (ta : Terminal F a)
    (tx : Terminal F x) (ax : a ≠ x) (xi : sing F x i) (ix : i ≠ x) :
    Depth F (pair F a x) 3 := by
  have di : Depth F (sing F i) 1 := Depth.next (Depth.base bot) (f.singles i)
    ⟨fun _ h => False.elim h,fun e => (show zero i from e.symm ▸ single_self F i)⟩
  have dx : Depth F (sing F x) 2 := Depth.next di (f.singles x)
    ⟨force (f.singles x) xi,fun e => ix (tx i (e.symm ▸ single_self F x)).symm⟩
  have fx := (counts f bot).pair ax
  exact Depth.next dx fx ⟨force fx (H7Exchange.right _ _ _),
    fun e => ax (ta _ (e.symm ▸ H7Exchange.left F a x))⟩

theorem Lifted.strong (l : Lifted F M p a i j x y) (f : Family F L) (bot : F zero) :
    Depth F (pair F a x) 3 := by
  have nd := l.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact raised f bot l.ta l.tx (by grind) l.xi l.neq

/-- The lifted pair has depth four even without knowing whether x lies
outside M. Otherwise both old flower and raised petal equal the lifted pair,
so x alone completes the prescribed minimum of cost two. -/
theorem Lifted.deep (l : Lifted F M p a i j x y)
    (f : Family F L) (bot : F zero) (cap : Cap F 6) :
    Depth F (pair F x y) 4 := by
  have hc := (counts f bot).good
  have q := faces hc f.meets cap l.depth l.target l.minimum
  have ft := l.tar f bot
  have rt := l.rose f bot
  have at' := rt _ l.core
  have xt := H7Exchange.left F x y
  have pt := pair_le ft at' xt
  have debt := debt_of_minimum l.target l.minimum (by simp)
  apply Classical.byContradiction
  intro bad
  have re : pair F i j = pair F x y := Classical.byContradiction
    (fun n => bad (Depth.next (l.toRaw.rdepth f bot cap) ft ⟨rt,n⟩))
  have pe : pair F a x = pair F x y := Classical.byContradiction
    (fun n => bad (Depth.next (l.strong f bot) ft ⟨pt,n⟩))
  have mi := q.xm.1 _ q.xx
  have mj := q.ym.1 _ q.yy
  have mx := pair_le l.target mi mj _ (re.symm ▸ xt)
  have fs := step_closed hc l.target debt.strict.1 mx
  have ad := step_incl F (pair F p a) x
  have ps := pair_le fs (ad _ (H7Exchange.right _ _ _)) (added F _ _)
  rw [pe,← re] at ps
  apply debt.not_one x mx
  apply incl_antisymm (step_le l.target debt.strict.1 mx)
  rw [← l.minimum.1]
  apply (grow_le_iff F fs _ _).mpr
  intro z hz
  rcases hz with h|h
  · exact ad _ h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ps _ (H7Exchange.left _ _ _)
    · exact ps _ (H7Exchange.right _ _ _)

theorem lifted_shape (l : Lifted F M p a i j x y)
    (f : Family F L) (bot : F zero) (cap : Cap F 6) : Shape F (quad l) := by
  have hc := (counts f bot).good
  have pc := pair_cap f bot cap
  have q := faces hc f.meets cap l.depth l.target l.minimum
  have nd := l.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have sy : Depth F (pair F a y) 2 := petal_depth f bot l.ta (by grind)
  have old (D : Region α) (fd : F D) (dx : D x) (dy : D y) :
      D i ∧ D j ∧ D a := ⟨force fd dx _ l.xi,force fd dy _ l.yj,l.old fd dx dy _ l.core⟩
  refine ⟨hc,cap,pc,l.depth,?_,?_,?_,fun _ d u v => (old _ d u v).2.2,
    shorten (l.strong f bot) (by decide),sy,shorten (l.deep f bot cap) (by decide)⟩
  · intro D fd dp dx dy
    obtain ⟨di,dj,da⟩ := old _ fd dx dy
    exact Depth.next q.dx fd ⟨step_le fd (pair_le fd dp da) di,
      fun eq => q.xy (eq.symm ▸ dj)⟩
  · intro D fd dp da dx
    exact climb q.dx fd (step_le fd (pair_le fd dp da) (force fd dx _ l.xi))
  · intro D fd dp da dy
    exact climb q.dy fd (step_le fd (pair_le fd dp da) (force fd dy _ l.yj))

/-- Instantiation of the abstract four-letter bound. In this round the
production derivation is reused with an arbitrary Shape. The original R18
module remains frozen. -/
theorem produce_shape (Q : Quad α) (f : Family F L) (stars : Stars F) (bot : F zero)
    (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (terms : ∀ x, S Q x → Terminal F x) (sh : Shape F Q) :
    ∃ (s : Schedule α) (K : List (Region α)), First F s (S Q) ∧ K.Nodup ∧
      G.length ≤ K.length + 3 ∧ ∀ U ∈ K, Positive F s Q U := by
  obtain ⟨s,P,K,first,nk,z,keys,groups,rev⟩ := ordered_table Q f bot all
  have neg := zero_loss (groups _ z) f bot terms (fun D fd _ i h => sh.triangle D fd i h)
  have bz : zero ∈ bad Q P K := List.mem_filter.mpr ⟨z,decide_eq_true neg⟩
  have sing (x : α) (t : labels [x] ∈ K) : sum4 Q (layer P (labels [x])) ≤ -2 :=
    single_loss f sh (groups _ t) (empty_singleton (groups _ t) f bot stars first terms)
  have singleBad (x : α) (outside : ¬ S Q x) : labels [x] ∈ bad Q P K := by
    have ix : labels [x] ∈ K := (keys _).mpr
      ⟨zero,terminal_single first bot (f.singles x) terms outside stars⟩
    exact List.mem_filter.mpr ⟨ix,decide_eq_true (sing x ix)⟩
  have lower := many_bad Q P K ng bz singleBad
  have allCaps : ∀ U ∈ K, sum4 Q (layer P U) ≤ 2 ∧
      (0 < sum4 Q (layer P U) → Positive F s Q U) := by
    intro U m
    have ex := groups _ m
    obtain ⟨J,nd,rfl⟩ := H7MaskAssembly.enumerate ng all U
    match J with
    | [] =>
      rw [show labels ([] : List α) = zero by funext a; simp [labels,zero]]
      exact ⟨by omega,fun p => False.elim (by omega)⟩
    | [x] =>
      have n := sing x m
      exact ⟨by omega,fun p => False.elim (by omega)⟩
    | x::y::J =>
      exact ⟨high_limit sh ex nd (by simp),high_positive f sh ex nd (by simp)⟩
  have bal := balance (fun U u => (allCaps U u).1)
  have nd : (good Q P K).Nodup := nk.sublist List.filter_sublist
  refine ⟨s,_,first,nd,by omega,?_⟩
  intro U h
  obtain ⟨m,p⟩ := List.mem_filter.mp h
  exact (allCaps U m).2 (of_decide_eq_true p)


set_option pp.fullNames true
#print axioms lifts
#print axioms Lifted.deep
#print axioms lifted_shape
#print axioms produce_shape
end
end H7Mixed
