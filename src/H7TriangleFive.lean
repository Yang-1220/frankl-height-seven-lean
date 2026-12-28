import H7TriangleFiveCount
import H7TriangleDoubleFloor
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


theorem Five.unsupported (q : Five F a b c i j)
    (ex : Exact F s (labels [a,b,c,i,j]) U H) : flag (box [a,b,c,i,j] H) 31 = 0 := by
  apply zero_flag
  intro t
  have act := (t5_31 q.nd ex).mp t
  obtain ⟨g⟩ := act
  let T := g.run ones
  have e := g.trace ones
  apply q.no T (g.real ones)
  intro x hx
  exact (show proj (labels [a,b,c,i,j]) T x from e.symm ▸ hx).2

theorem Five.score (q : Five F a b c i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    let K := box [a,b,c,i,j] H
    total (price (votes [a,b,c,i,j])) H ≤
      3 + 3 * (five4 K : Int) - 3 * (five1 K : Int) - 5 * (flag K 0 : Int) ∧
    total (price (votes [a,b,c,i,j])) H ≤
      2 + 3 * (five4 K : Int) - 2 * (five1 K : Int) - 5 * (flag K 0 : Int) := by
  intro K
  obtain ⟨x,y⟩ := five_net (meet_box ctx.toSystem ex)
  have a := upper5 ex
  have t := q.unsupported ex
  unfold K
  omega

theorem Five.empty (q : Five F a b c i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,i,j]) zero H) :
    total (price (votes [a,b,c,i,j])) H < 0 := by
  let K := box [a,b,c,i,j] H
  have n := (q.score ctx ex).1
  have eq := (flag_iff K 0).mpr (eq_zero_iff ctx.toSystem ex)
  have hi := five_quad_cap K
  have low : 5 ≤ five1 K := by
    have h1 := (flag_iff K 1).mpr ((t5_1 q.nd ex).mpr
      (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
    have h2 := (flag_iff K 2).mpr ((t5_2 q.nd ex).mpr
      (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
    have h4 := (flag_iff K 4).mpr ((t5_4 q.nd ex).mpr
      (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
    have h8 := (flag_iff K 8).mpr ((t5_8 q.nd ex).mpr
      (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
    have h16 := (flag_iff K 16).mpr ((t5_16 q.nd ex).mpr
      (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
    unfold five1
    omega
  unfold K at eq hi low
  omega

theorem Five.single (q : Five F a b c i j) (ctx : World F L G)
    (fst : First F s (labels [a,b,c,i,j]))
    (ex : Exact F s (labels [a,b,c,i,j]) (labels [h]) H) :
    total (price (votes [a,b,c,i,j])) H ≤ 0 := by
  let K := box [a,b,c,i,j] H
  obtain ⟨one,two⟩ := q.score ctx ex
  have eq := (flag_iff K 0).mpr (presingle ctx.toSystem (ctx.terms _) fst ex)
  have hi : five4 K ≤ 3 := by
    have e27 : flag K 27 = 0 := absent ctx (by simp : [h].Nodup) (t5_27 q.nd ex) q.abij (by simp)
    have e29 : flag K 29 = 0 := absent ctx (by simp : [h].Nodup) (t5_29 q.nd ex) q.acij (by simp)
    have := flag_small K 15
    have := flag_small K 23
    have := flag_small K 30
    unfold five4
    omega
  by_cases t15 : 15 ∈ K
  · have low : 4 ≤ five1 K := by
      have active := (t5_15 q.nd ex).mp t15
      have h1 := (flag_iff K 1).mpr ((t5_1 q.nd ex).mpr
        (q.ci.allOnes ctx active (by simp)))
      have h2 := (flag_iff K 2).mpr ((t5_2 q.nd ex).mpr
        (q.ci.allOnes ctx active (by simp)))
      have h4 := (flag_iff K 4).mpr ((t5_4 q.nd ex).mpr
        (q.ci.allOnes ctx active (by simp)))
      have h8 := (flag_iff K 8).mpr ((t5_8 q.nd ex).mpr
        (q.ci.allOnes ctx active (by simp)))
      unfold five1
      omega
    unfold K at eq hi low
    omega
  by_cases t23 : 23 ∈ K
  · have low : 4 ≤ five1 K := by
      have active := (t5_23 q.nd ex).mp t23
      have h1 := (flag_iff K 1).mpr ((t5_1 q.nd ex).mpr
        (q.cj.allOnes ctx active (by simp)))
      have h2 := (flag_iff K 2).mpr ((t5_2 q.nd ex).mpr
        (q.cj.allOnes ctx active (by simp)))
      have h4 := (flag_iff K 4).mpr ((t5_4 q.nd ex).mpr
        (q.cj.allOnes ctx active (by simp)))
      have h16 := (flag_iff K 16).mpr ((t5_16 q.nd ex).mpr
        (q.cj.allOnes ctx active (by simp)))
      unfold five1
      omega
    unfold K at eq hi low
    omega
  have cap : five4 K ≤ 1 := by
    have e27 : flag K 27 = 0 := absent ctx (by simp : [h].Nodup) (t5_27 q.nd ex) q.abij (by simp)
    have e29 : flag K 29 = 0 := absent ctx (by simp : [h].Nodup) (t5_29 q.nd ex) q.acij (by simp)
    have := flag_small K 30
    have := zero_flag t15
    have := zero_flag t23
    unfold five4
    omega
  unfold K at eq cap
  omega

theorem Five.large (q : Five F a b c i j) (ctx : World F L G)
    (nd : J.Nodup) (len : 2 ≤ J.length)
    (ex : Exact F s (labels [a,b,c,i,j]) (labels J) H) :
    five4 (box [a,b,c,i,j] H) = 0 := by
  have h15 := absent ctx nd (t5_15 q.nd ex) q.ci.sq.full (by omega)
  have h23 := absent ctx nd (t5_23 q.nd ex) q.cj.sq.full (by omega)
  have h27 := absent ctx nd (t5_27 q.nd ex) q.abij (by omega)
  have h29 := absent ctx nd (t5_29 q.nd ex) q.acij (by omega)
  have h30 := absent ctx nd (t5_30 q.nd ex) q.bcij (by omega)
  unfold five4
  omega

theorem Five.high (q : Five F a b c i j) (ctx : World F L G)
    (nd : J.Nodup) (len : 3 ≤ J.length)
    (ex : Exact F s (labels [a,b,c,i,j]) (labels J) H) :
    total (price (votes [a,b,c,i,j])) H ≤ 0 := by
  have zero := q.large ctx nd (by omega) ex
  have full := q.unsupported ex
  have hi := upper5 ex
  have triples : five3 (box [a,b,c,i,j] H) = 0 := by
    have h7 := absent ctx nd (t5_7 q.nd ex) q.ci.sq.abc (by omega)
    have h11 := absent ctx nd (t5_11 q.nd ex) q.ci.sq.abd (by omega)
    have h13 := absent ctx nd (t5_13 q.nd ex) q.ci.sq.acd (by omega)
    have h14 := absent ctx nd (t5_14 q.nd ex) q.ci.sq.bcd (by omega)
    have h19 := absent ctx nd (t5_19 q.nd ex) q.cj.sq.abd (by omega)
    have h21 := absent ctx nd (t5_21 q.nd ex) q.cj.sq.acd (by omega)
    have h22 := absent ctx nd (t5_22 q.nd ex) q.cj.sq.bcd (by omega)
    have h25 := absent ctx nd (t5_25 q.nd ex) q.aij (by omega)
    have h26 := absent ctx nd (t5_26 q.nd ex) q.bij (by omega)
    have h28 := absent ctx nd (t5_28 q.nd ex) q.cij (by omega)
    unfold five3
    omega
  omega

theorem Five.double (q : Five F a b c i j) (ctx : World F L G)
    (ne : u ≠ v) (ex : Exact F s (labels [a,b,c,i,j]) (labels [u,v]) H) :
    total (price (votes [a,b,c,i,j])) H ≤ 0 := by
  have big := q.large ctx (by simp [ne] : [u,v].Nodup) (by simp) ex
  have hi := (q.score ctx ex).1
  rcases double_floor ctx ne ex with z | ⟨x,mx,act⟩
  · have e := (flag_iff _ _).mpr ((in_zero ex).mpr z)
    omega
  · have low : 1 ≤ five1 (box [a,b,c,i,j] H) := by
      simp [labels] at mx
      unfold five1
      rcases mx with rfl|rfl|rfl|rfl|rfl
      · have := (flag_iff _ _).mpr ((t5_1 q.nd ex).mpr act)
        omega
      · have := (flag_iff _ _).mpr ((t5_2 q.nd ex).mpr act)
        omega
      · have := (flag_iff _ _).mpr ((t5_4 q.nd ex).mpr act)
        omega
      · have := (flag_iff _ _).mpr ((t5_8 q.nd ex).mpr act)
        omega
      · have := (flag_iff _ _).mpr ((t5_16 q.nd ex).mpr act)
        omega
    omega

theorem no_five (ctx : World F L G) (q : Five F a b c i j) : False := by
  obtain ⟨s,J,H,fst,nd,ex,pos⟩ :=
    testPositive ctx.toSystem (labels [a,b,c,i,j]) (votes [a,b,c,i,j]) (all_votes _)
      (fun _ _ _ ex => q.empty ctx ex)
  match J with
  | [] =>
    have e : labels ([] : List α) = zero := by funext z; simp [labels,zero]
    rw [e] at ex
    have := q.empty ctx ex
    omega
  | [h] => exact Int.not_lt_of_ge (q.single ctx fst ex) pos
  | [u,v] => exact Int.not_lt_of_ge (q.double ctx (by simpa using nd) ex) pos
  | _::_::_::_ => exact Int.not_lt_of_ge (q.high ctx nd (by simp) ex) pos

#check no_five
#print axioms Five.empty
#print axioms Five.single
#print axioms Five.double
#print axioms Five.high
#print axioms no_five
end
end H7Triangle

