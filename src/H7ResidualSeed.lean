import H7FlowerKernel
import H7PetalSlots

/-! The actual two remaining local tests at a vertex and a chosen
minimum pair suffice to orient its antipode, recover the unique center,
and force pendant successors of either petal outside the target. -/
namespace H7ResidualSeed
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7FlowerKernel H7PetalSlots Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A M R T U V D N : Region α} {L : List (Region α)}
variable {p a i j b t : α}

def NoInterior (F : Region α → Prop) (R M : Region α) :=
  ∀ T, Vertex F T → Incl R T → Incl T M → False

structure Raw (F : Region α → Prop) (A M R : Region α) (p a i j : α) : Prop where
  source : A = pair F p a
  depth : Depth F A 4
  target : F M
  minimum : Minimum F A M [i,j]
  row : R = pair F i j
  termP : Terminal F p
  termA : Terminal F a
  blocked : Blocked F A M p a
  clear : NoInterior F R M

theorem Raw.flip (b : Raw F A M R p a i j) : Raw F A M R a p i j :=
  ⟨b.source.trans (flip_pair F p a),b.depth,b.target,b.minimum,b.row,b.termA,b.termP,
    fun x y m => (b.blocked x y m).symm,b.clear⟩

theorem Raw.thin (b : Raw F A M R p a i j) (hc : ClosedWhenGood F) : ¬ Depth F R 4 := by
  have nd := minimum_nodup F hc b.target b.minimum
  have ne : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have h := (grow_le_iff F b.target A [i,j]).mp
    (show Incl (grow F A [i,j]) M by rw [b.minimum.1]; exact incl_refl _)
  have rm : Incl R M := by
    rw [b.row]
    exact pair_le b.target (h _ (Or.inr (by simp))) (h _ (Or.inr (by simp)))
  exact fun dep => b.clear R ⟨dep,i,j,ne,b.row⟩ (incl_refl _) rm

theorem Raw.seed (b : Raw F A M R p a i j) (hc : ClosedWhenGood F) (hit : R a) :
    Seed F A M R p a i j :=
  ⟨b.source,b.depth,b.target,b.minimum,b.row,hit,b.termA,b.thin hc,b.blocked⟩

def External (F : Region α → Prop) (M : Region α) (i : α) :=
  ∀ t, t ≠ i → sing F t i → ¬ M t

structure Data (F : Region α → Prop) (A M R : Region α) (p a i j : α) : Prop
    extends Seed F A M R p a i j where
  other : Terminal F p
  extI : External F M i
  extJ : External F M j

theorem external_of (f : Family F L) (bot : F zero) (stars : Stars F)
    (b : Seed F A M R p a i j) (clear : NoInterior F R M)
    {x y : α} (rxy : R = pair F x y) : External F M x := by
  intro t ne tx mt
  have hc := (counts f bot).good
  have d3 := b.r3 f bot
  have tr : ¬ R t := by
    intro rt
    rw [b.singleton f bot stars rt] at tx
    exact ne (show x=t by simpa [labels] using tx).symm
  have ry : R y := by rw [rxy]; exact H7Exchange.right _ _ _
  have my := b.lower.2.2.2 _ ry
  have ft := pair_closed hc b.target mt my
  have sub : Incl R (pair F t y) := by
    rw [rxy]
    exact pair_le ft (force ft (H7Exchange.left _ _ _) _ tx) (H7Exchange.right _ _ _)
  have d4 := Depth.next d3 ft (show Proper R (pair F t y) from
    ⟨sub,fun eq => tr (eq.symm ▸ H7Exchange.left F t y)⟩)
  have ty : t ≠ y := fun e => tr (e.symm ▸ ry)
  exact clear _ ⟨d4,t,y,ty,rfl⟩ sub (pair_le b.target mt my)

theorem Raw.data (b : Raw F A M R p a i j) (f : Family F L)
    (bot : F zero) (stars : Stars F) (hit : R a) : Data F A M R p a i j := by
  have s := b.seed (counts f bot).good hit
  exact ⟨s,b.termP,external_of f bot stars s b.clear b.row,
    external_of f bot stars s b.clear (b.row.trans (flip_pair _ _ _))⟩

theorem Raw.orient (b : Raw F A M R p a i j) (f : Family F L)
    (bot : F zero) (stars : Stars F) :
    Data F A M R p a i j ∨ Data F A M R a p i j := by
  have hit := b.blocked i j b.minimum
  rw [← b.row] at hit
  exact hit.elim (fun v => Or.inr (b.flip.data f bot stars v))
    (fun v => Or.inl (b.data f bot stars v))

theorem Data.nd (b : Data F A M R p a i j) (hc : ClosedWhenGood F) : [p,a,i,j].Nodup := by
  have e := b.outside hc
  have ij := minimum_nodup F hc b.target b.minimum
  have pa : p ≠ a := fun eq => b.opp hc (eq.symm ▸ b.hit)
  have pi' : p ≠ i := fun eq => e.1 (eq ▸ b.ap)
  have pj : p ≠ j := fun eq => e.2 (eq ▸ b.ap)
  have ai : a ≠ i := fun eq => e.1 (eq ▸ b.ax)
  have aj : a ≠ j := fun eq => e.2 (eq ▸ b.ax)
  simp [pa,pi',pj,ai,aj,show i ≠ j by simpa using ij]

theorem Data.target_eq (b : Data F A M R p a i j)
    (hc : ClosedWhenGood F) : M = step F R p := by
  have low := b.lower.2.2.2
  have mp := b.lower.1 _ b.ap
  have fs := step_closed hc b.target low mp
  have ar : Incl A (step F R p) := by
    rw [b.source]
    exact pair_le fs (added F _ _) (step_incl F _ _ _ b.hit)
  exact incl_antisymm (b.lift fs ar (step_incl F _ _)) (step_le b.target low mp)

#print axioms Raw.orient
#print axioms Data.nd
#print axioms Data.target_eq
#print axioms external_of
end
end H7ResidualSeed
