import H7MaskGrowth

/-! Normalize an actual rank-four minimum-pair interval and an independent
positive cubic into the catalogue coordinates. No class codes, side depth
upper bounds, pair cap or trace-size rank assumptions are inputs. -/
namespace H7MaskNormalize
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer H7MaskSingle H7MaskGrowth Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {B : Alphabet α}
variable {M A X Y D : Region α} {L : List (Region α)} {x y : α}

theorem complement_count (L : List (Region α)) (x : α) :
    (containing L x).length + off L x = L.length := by
  induction L with
  | nil => rfl
  | cons d l ih =>
    unfold containing off at *
    by_cases z : d x <;> simp [z] at * <;> omega

theorem pair_cap (f : Family F L) (bot : F zero) (cap : Cap F 6) : PairCap F 4 := by
  apply rank_cap_from_frequencies f.exactRows f.nd bot f.meets _ cap (by decide)
  intro x
  have := complement_count L x
  have := f.weak x
  omega

structure Faces (F : Region α → Prop) (A M X Y : Region α) (x y : α) : Prop where
  ax : Proper A X
  ay : Proper A Y
  xm : Proper X M
  ym : Proper Y M
  dx : Depth F X 5
  dy : Depth F Y 5
  ux : ¬ Depth F X 6
  uy : ¬ Depth F Y 6
  disjoint : ∀ z, X z → Y z → A z
  xx : X x
  yy : Y y
  xy : ¬ X y
  yx : ¬ Y x

theorem faces (closed : ClosedWhenGood F) (meet : InterClosed F) (cap : Cap F 6)
    (d : Depth F A 4) (fm : F M) (min : Minimum F A M [x,y]) :
    Faces F A M (step F A x) (step F A y) x y := by
  have debt := debt_of_minimum fm min (by simp)
  have lower := (grow_le_iff F fm A [x,y]).mp (show Incl (grow F A [x,y]) M by
    rw [min.1]; exact incl_refl _)
  have mx := lower x (Or.inr (by simp))
  have my := lower y (Or.inr (by simp))
  have ax := step_incl F A x
  have ay := step_incl F A y
  have xx := added F A x
  have yy := added F A y
  have xm : Proper (step F A x) M := ⟨step_le fm debt.strict.1 mx,debt.not_one x mx⟩
  have ym : Proper (step F A y) M := ⟨step_le fm debt.strict.1 my,debt.not_one y my⟩
  have fx := step_closed closed fm debt.strict.1 mx
  have fy := step_closed closed fm debt.strict.1 my
  have completeXY (Z : Region α) (fz : F Z) (az : Incl A Z) (zx : Z x) (zy : Z y) :
      Incl M Z := by
    rw [← min.1]
    apply (grow_le_iff F fz A [x,y]).mpr
    intro h h0
    rcases h0 with h0|h0
    · exact az h h0
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
      rcases h0 with rfl|rfl
      · exact zx
      · exact zy
  have xy : ¬ step F A x y := fun h => xm.2
    (incl_antisymm xm.1 (completeXY _ fx ax xx h))
  have yx : ¬ step F A y x := fun h => ym.2
    (incl_antisymm ym.1 (completeXY _ fy ay h yy))
  have aX : Proper A (step F A x) := ⟨ax,fun e => yx (ay _ (e.symm ▸ xx))⟩
  have aY : Proper A (step F A y) := ⟨ay,fun e => xy (ax _ (e.symm ▸ yy))⟩
  have dx := Depth.next d fx aX
  have dy := Depth.next d fy aY
  have ux : ¬ Depth F (step F A x) 6 := fun h =>
    Nat.not_succ_le_self 6 (cap _ _ (Depth.next h fm xm))
  have uy : ¬ Depth F (step F A y) 6 := fun h =>
    Nat.not_succ_le_self 6 (cap _ _ (Depth.next h fm ym))
  refine ⟨aX,aY,xm,ym,dx,dy,ux,uy,?_,xx,yy,xy,yx⟩
  intro z zx zy
  have c := face meet fx ax d dy uy ay ux
  rcases c with eq|eq
  · rw [← eq]
    exact ⟨zx,zy⟩
  · exact False.elim (yx (eq ▸ xx))

def ac (j : Nat) := if j = 1 then 1 else 0
def xc (j : Nat) := if j = 1 ∨ j = 2 then 1 else 0
def yc (j : Nat) := if j = 1 ∨ j = 3 then 1 else 0
def mc (j : Nat) := if j = 0 then 0 else 1
def Profile (A X Y M : Region α) (b : α) (j : Fin 5) :=
  bit A b = ac j ∧ bit X b = xc j ∧ bit Y b = yc j ∧ bit M b = mc j

theorem profile (q : Faces F A M X Y x y) (b : α) :
    ∃ j : Fin 5, Profile A X Y M b j := by
  by_cases a : A b
  · have x' := q.ax.1 _ a
    have y' := q.ay.1 _ a
    have m := q.xm.1 _ x'
    exact ⟨1,by simp [Profile,bit,a,x',y',m,ac,xc,yc,mc] <;> decide⟩
  by_cases x' : X b
  · have y' : ¬ Y b := fun h => a (q.disjoint _ x' h)
    have m := q.xm.1 _ x'
    exact ⟨2,by simp [Profile,bit,a,x',y',m,ac,xc,yc,mc] <;> decide⟩
  by_cases y' : Y b
  · have m := q.ym.1 _ y'
    exact ⟨3,by simp [Profile,bit,a,x',y',m,ac,xc,yc,mc] <;> decide⟩
  by_cases m : M b
  · exact ⟨4,by simp [Profile,bit,a,x',y',m,ac,xc,yc,mc] <;> decide⟩
  · exact ⟨0,by simp [Profile,bit,a,x',y',m,ac,xc,yc,mc] <;> decide⟩

theorem table : ∀ j k : Fin 5,
    3 + 32*ac j + 64*ac k = H7Trace.aMask j k ∧
    7 + 32*xc j + 64*xc k = H7Trace.xMask j k ∧
    11 + 32*yc j + 64*yc k = H7Trace.yMask j k ∧
    15 + 32*mc j + 64*mc k = H7Trace.mMask j k := by decide +kernel

theorem coordinates (q : Faces F A M X Y B.x B.y)
    (p : A B.p) (a : A B.a) (out : ¬ M B.u) :
    ∃ j k : Fin 5, mask B A = H7Trace.aMask j k ∧ mask B X = H7Trace.xMask j k ∧
      mask B Y = H7Trace.yMask j k ∧ mask B M = H7Trace.mMask j k := by
  obtain ⟨j,av,xv,yv,mv⟩ := profile q B.v
  obtain ⟨k,aw,xw,yw,mw⟩ := profile q B.w
  obtain ⟨oa,ox,oy,om⟩ := table j k
  have ax : ¬ A B.x := fun b => q.yx (q.ay.1 _ b)
  have ay : ¬ A B.y := fun b => q.xy (q.ax.1 _ b)
  have xu : ¬ X B.u := fun b => out (q.xm.1 _ b)
  have yu : ¬ Y B.u := fun b => out (q.ym.1 _ b)
  have au : ¬ A B.u := fun b => xu (q.ax.1 _ b)
  have xp := q.ax.1 _ p
  have xa := q.ax.1 _ a
  have yp := q.ay.1 _ p
  have ya := q.ay.1 _ a
  have mp := q.xm.1 _ xp
  have ma := q.xm.1 _ xa
  have mx := q.xm.1 _ q.xx
  have my := q.ym.1 _ q.yy
  refine ⟨j,k,?_,?_,?_,?_⟩
  · rw [mask_nat,bit1 _ _ p,bit1 _ _ a,bit0 _ _ ax,bit0 _ _ ay,bit0 _ _ au,av,aw]
    exact oa
  · rw [mask_nat,bit1 _ _ xp,bit1 _ _ xa,bit1 _ _ q.xx,bit0 _ _ q.xy,bit0 _ _ xu,xv,xw]
    exact ox
  · rw [mask_nat,bit1 _ _ yp,bit1 _ _ ya,bit0 _ _ q.yx,bit1 _ _ q.yy,bit0 _ _ yu,yv,yw]
    exact oy
  · rw [mask_nat,bit1 _ _ mp,bit1 _ _ ma,bit1 _ _ mx,bit1 _ _ my,bit0 _ _ out,mv,mw]
    exact om

/-- Ambient event assumptions, without implementation masks, rank-four
pair cap, normalized codes or ordered seven-letter hypotheses. -/
structure CubicEvent (F : Region α → Prop) (B : Alphabet α) (M : Region α) : Prop where
  target : F M
  depth : Depth F (pair F B.p B.a) 4
  minimum : Minimum F (pair F B.p B.a) M [B.x,B.y]
  core : pair F B.x B.y B.a
  cubic : Cubic F B
  ax : cl F (labels [B.u,B.v,B.w]) B.a
  xx : cl F (labels [B.u,B.v,B.w]) B.x
  exterior : ¬ M B.u

theorem normalized (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (tx : Terminal F B.x) (e : CubicEvent F B M) :
    ∃ g : Geometry F B, mask B M = H7Trace.mMask g.j g.k ∧
      g.xrow = step F g.arow B.x ∧ g.yrow = step F g.arow B.y := by
  have closed := closed_of_finite_meets F f.meets L (fun D => (f.exactRows D).mpr)
  have q := faces closed f.meets cap e.depth e.target e.minimum
  have p := H7Exchange.left F B.p B.a
  have a := H7Exchange.right F B.p B.a
  obtain ⟨j,k,am,xm,ym,mm⟩ := coordinates q p a e.exterior
  have flower : ∀ D, F D → D B.x → D B.y → D B.a :=
    fun _ fd x y => pair_le fd x y _ e.core
  have forced : ∀ D, F D → D B.u → D B.v → D B.w → D B.a ∧ D B.x := by
    intro D fd u v w
    have lower : Incl (labels [B.u,B.v,B.w]) D := by simp [Incl,labels,u,v,w]
    exact ⟨e.ax _ fd lower,e.xx _ fd lower⟩
  have gr := growth f.meets e.cubic bot (f.singles _) tx (depth_closed F q.dx)
    (q.ax.1 _ a) q.xx q.xy
  exact ⟨⟨f.meets,closed,cap,pair_cap f bot cap,_,_,_,j,k,j.isLt,k.isLt,
    am,xm,ym,rfl,e.depth,q.ax,q.ay,q.dx,q.dy,q.ux,q.uy,flower,forced,gr⟩,mm,rfl,rfl⟩

#print axioms pair_cap
#print axioms faces
#print axioms coordinates
#print axioms normalized
end
end H7MaskNormalize
