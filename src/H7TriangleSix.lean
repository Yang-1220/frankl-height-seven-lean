import H7TriangleSixZero
import H7TriangleSixMenu

/-! The one-switch account is a sparse integral certificate. Sum the
displayed actual minimum and intersection inequalities; integer rounding
pays the last half unit. No linear-program oracle is used in the proof. -/
namespace H7Triangle
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Branches H7Ordered
open H7OrderedBasis H7OrderedMargins H7Leaf Classical
noncomputable section
universe ℓ
variable {α : Type ℓ} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B M N : Region α}
variable {p a b c d e i j h k t u v w x y z : α} {r n : Nat}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


theorem singles_high (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 29 + flag K 45 + flag K 61 ≤ 1 ∧ flag K 30 + flag K 46 ≤ 1 := by
  intro K
  have n := q.nd
  simp at n
  have h29_45 : flag K 29 + flag K 45 ≤ 1 := by
    refine exclude_pair ctx (by simp : [h].Nodup)
      (t6_29 q.nd ex) (t6_45 q.nd ex) q.q.acd rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  have h29_61 : flag K 29 + flag K 61 ≤ 1 := by
    refine exclude_pair ctx (by simp : [h].Nodup)
      (t6_29 q.nd ex) (t6_61 q.nd ex) q.q.acd rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e j
    simp [labels] at this
    grind
  have h45_61 : flag K 45 + flag K 61 ≤ 1 := by
    refine exclude_pair ctx (by simp : [h].Nodup)
      (t6_45 q.nd ex) (t6_61 q.nd ex) q.q.acd rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  have h30_46 : flag K 30 + flag K 46 ≤ 1 := by
    refine exclude_pair ctx (by simp : [h].Nodup)
      (t6_30 q.nd ex) (t6_46 q.nd ex) q.q.bcd rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  omega

theorem singles6 (q : Cone F a b c d i j) (ctx : World F L G)
    (fst : First F s (labels [a,b,c,d,i,j]))
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    total (price (votes [a,b,c,d,i,j])) H ≤ 0 := by
  let K := box [a,b,c,d,i,j] H
  have f0 := (flag_iff K 0).mpr (presingle ctx.toSystem (ctx.terms _) fst ex)
  obtain ⟨f55,f59,f15,f31,f47,f63⟩ := no_top q ctx (by simp : [h].Nodup) (by simp) ex
  have meet : Meet K := meet_box ctx.toSystem ex
  obtain ⟨ha,hb⟩ := singles_high q ctx ex
  have h1 : flag K 18 + flag K 57 ≤ 1 + flag K 16 := charge meet 18 57
  have h2 : flag K 23 + flag K 43 ≤ 1 + flag K 3 := charge meet 23 43
  have h3 : flag K 27 + flag K 39 ≤ 1 + flag K 3 := charge meet 27 39
  have h4 : flag K 34 + flag K 57 ≤ 1 + flag K 32 := charge meet 34 57
  have c30x4 := q.pay30x4 ctx ex
  have c46x4 := q.pay46x4 ctx ex
  have c51x2 := q.pay51x2 ctx ex
  have c53x16 := q.pay53x16 ctx ex
  have c53x32 := q.pay53x32 ctx ex
  have c23x1 := q.pay23x1 ctx ex
  have c27x2 := q.pay27x2 ctx ex
  have c39x1 := q.pay39x1 ctx ex
  have c43x2 := q.pay43x2 ctx ex
  have c61x8 := q.pay61x8 ctx ex
  have combined := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) hb) h1) h2) h3) h4) c30x4) c46x4) c51x2) c51x2) c53x16) c53x32) c23x1) c27x2) c39x1) c43x2) c61x8) c61x8)
  have net : 2*gains6 K ≤ 2*costs6 K+1 := by
    clear ha hb h1 h2 h3 h4 c30x4 c46x4 c51x2 c53x16 c53x32 c23x1 c27x2 c39x1 c43x2 c61x8
    unfold gains6 costs6
    dsimp only [K] at *
    omega
  have hi : total (price (votes [a,b,c,d,i,j])) H ≤ 2*((gains6 K : Int) - costs6 K) := upper6 q ex
  omega

theorem no_cone (q : Cone F a b c d i j) (ctx : World F L G) : False := by
  obtain ⟨s,J,H,fst,nd,ex,pos⟩ :=
    testPositive ctx.toSystem (labels [a,b,c,d,i,j]) (votes [a,b,c,d,i,j]) (all_votes _)
      (fun _ _ _ ex => zero6 q ctx ex)
  match J with
  | [] =>
    have e : labels ([] : List α) = zero := by funext z; simp [labels,zero]
    rw [e] at ex
    have := zero6 q ctx ex
    omega
  | [h] => exact Int.not_lt_of_ge (singles6 q ctx fst ex) pos
  | _::_::_ => exact Int.not_lt_of_ge (sixDouble q ctx nd (by simp) ex) pos

/-- Six-toggle obstruction, including the unsupported union case. -/
theorem no_ridge (ctx : World F L G) (q : Ridge F a b c d) : False := by
  obtain ⟨_,_,_,_,z⟩ := q.cone ctx
  exact no_cone z ctx

#print axioms singles6
#print axioms no_ridge
end
end H7Triangle
