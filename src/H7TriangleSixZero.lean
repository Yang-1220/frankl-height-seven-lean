import H7TriangleSixCatalog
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

theorem absent {m : Nat} {X : List α} (ctx : World F L G) (nd : J.Nodup)
    (tag : m∈box I H ↔ Active F s (labels I) (labels X) (labels J))
    (rk : Rank F X r) (bad : 6 < r+J.length) : flag (box I H) m = 0 :=
  zero_flag fun h => Nat.not_le_of_lt bad (rk.bound ctx (tag.mp h) nd)

theorem exclude_pair {m n' : Nat} {D X Y : List α} (ctx : World F L G)
    (nd : J.Nodup)
    (tag1 : m∈box I H ↔ Active F s (labels I) (labels X) (labels J))
    (tag2 : n'∈box I H ↔ Active F s (labels I) (labels Y) (labels J))
    (rk : Rank F D r) (full : r+J.length=6)
    (sub1 : Incl (labels D) (labels X)) (sub2 : Incl (labels D) (labels Y))
    (ne : labels X ≠ labels Y) : flag (box I H) m + flag (box I H) n' ≤ 1 := by
  have no : flag (box I H) m = 1 → flag (box I H) n' = 1 → False := by
    simp only [flag_iff]
    exact fun h1 h2 => ne (unique_over ctx rk nd full (tag1.mp h1) (tag2.mp h2) sub1 sub2)
  have := flag_small (box I H) m
  have := flag_small (box I H) n'
  by_cases eq : flag (box I H) m = 1
  · have nc : flag (box I H) n' ≠ 1 := no eq
    omega
  · omega

theorem full_codes (q : Cone F a b c d i j)
    (ctx : World F L G) (ex : Exact F s (labels [a,b,c,d,i,j]) zero H) :
    let K := box [a,b,c,d,i,j] H
    flag K 15 + flag K 31 + flag K 47 + flag K 63 ≤ 1 := by
  intro K
  have eq : zero = labels ([] : List α) := by funext x; simp [labels,zero]
  rw [eq] at ex
  have n := q.nd
  simp at n
  have a15_31 : flag K 15 + flag K 31 ≤ 1 := by
    refine exclude_pair ctx (by simp : ([] : List α).Nodup)
      (t6_15 q.nd ex) (t6_31 q.nd ex) q.q.full rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  have a15_47 : flag K 15 + flag K 47 ≤ 1 := by
    refine exclude_pair ctx (by simp : ([] : List α).Nodup)
      (t6_15 q.nd ex) (t6_47 q.nd ex) q.q.full rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e j
    simp [labels] at this
    grind
  have a15_63 : flag K 15 + flag K 63 ≤ 1 := by
    refine exclude_pair ctx (by simp : ([] : List α).Nodup)
      (t6_15 q.nd ex) (t6_63 q.nd ex) q.q.full rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  have a31_47 : flag K 31 + flag K 47 ≤ 1 := by
    refine exclude_pair ctx (by simp : ([] : List α).Nodup)
      (t6_31 q.nd ex) (t6_47 q.nd ex) q.q.full rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  have a31_63 : flag K 31 + flag K 63 ≤ 1 := by
    refine exclude_pair ctx (by simp : ([] : List α).Nodup)
      (t6_31 q.nd ex) (t6_63 q.nd ex) q.q.full rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e j
    simp [labels] at this
    grind
  have a47_63 : flag K 47 + flag K 63 ≤ 1 := by
    refine exclude_pair ctx (by simp : ([] : List α).Nodup)
      (t6_47 q.nd ex) (t6_63 q.nd ex) q.q.full rfl (by simp [Incl,labels])
      (by simp [Incl,labels]) ?_
    intro e
    have := congrFun e i
    simp [labels] at this
    grind
  omega

theorem zero6 (q : Cone F a b c d i j)
    (ctx : World F L G) (ex : Exact F s (labels [a,b,c,d,i,j]) zero H) :
    total (price (votes [a,b,c,d,i,j])) H < 0 := by
  let K := box [a,b,c,d,i,j] H
  have n := q.nd
  simp at n
  have c0 := (flag_iff K 0).mpr (eq_zero_iff ctx.toSystem ex)
  have c1 := (flag_iff K 1).mpr ((t6_1 q.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have c2 := (flag_iff K 2).mpr ((t6_2 q.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have c4 := (flag_iff K 4).mpr ((t6_4 q.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have c8 := (flag_iff K 8).mpr ((t6_8 q.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have c16 := (flag_iff K 16).mpr ((t6_16 q.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have c32 := (flag_iff K 32).mpr ((t6_32 q.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have c3 := (flag_iff K 3).mpr ((t6_3 q.nd ex).mpr
    (q.zeroXY ctx (t:=c) (by simp) (by grind) (by simp) (by simp)))
  have c5 := (flag_iff K 5).mpr ((t6_5 q.nd ex).mpr
    (q.zeroXY ctx (t:=c) (by simp) (by grind) (by simp) (by simp)))
  have c9 := (flag_iff K 9).mpr ((t6_9 q.nd ex).mpr
    (q.zeroXY ctx (t:=d) (by simp) (by grind) (by simp) (by simp)))
  have c6 := (flag_iff K 6).mpr ((t6_6 q.nd ex).mpr
    (q.zeroXY ctx (t:=c) (by simp) (by grind) (by simp) (by simp)))
  have c10 := (flag_iff K 10).mpr ((t6_10 q.nd ex).mpr
    (q.zeroXY ctx (t:=d) (by simp) (by grind) (by simp) (by simp)))
  have c17 := (flag_iff K 17).mpr ((t6_17 q.nd ex).mpr (q.zeroAU ctx (by simp)))
  have c33 := (flag_iff K 33).mpr ((t6_33 q.nd ex).mpr (q.zeroAU ctx (by simp)))
  have loss : 22 ≤ costs6 K := by unfold costs6; omega
  have high : flag K 15 + flag K 31 + flag K 47 + flag K 63 ≤ 1 := full_codes q ctx ex
  have gain : gains6 K ≤ 20 := by
    have f29 := flag_small K 29
    have f45 := flag_small K 45
    have f30 := flag_small K 30
    have f46 := flag_small K 46
    have f51 := flag_small K 51
    have f53 := flag_small K 53
    have f57 := flag_small K 57
    have f23 := flag_small K 23
    have f27 := flag_small K 27
    have f39 := flag_small K 39
    have f43 := flag_small K 43
    have f55 := flag_small K 55
    have f59 := flag_small K 59
    have f61 := flag_small K 61
    unfold gains6
    omega
  have hi : total (price (votes [a,b,c,d,i,j])) H ≤ 2*((gains6 K : Int) - costs6 K) := upper6 q ex
  omega

theorem no_top (q : Cone F a b c d i j) (ctx : World F L G)
    (nd : J.Nodup) (lo : 1 ≤ J.length) (ex : Exact F s (labels [a,b,c,d,i,j]) (labels J) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 55 = 0 ∧ flag K 59 = 0 ∧ flag K 15 = 0 ∧ flag K 31 = 0 ∧ flag K 47 = 0 ∧ flag K 63 = 0 := by
  intro K
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact absent ctx nd (t6_55 q.nd ex)
      (q.abtij ctx (t:=c) (by simp)) (by omega)
  · exact absent ctx nd (t6_59 q.nd ex)
      (q.abtij ctx (t:=d) (by simp)) (by omega)
  · exact absent ctx nd (t6_15 q.nd ex)
      (q.q.full.mono (by simp [Incl,labels])) (by omega)
  · exact absent ctx nd (t6_31 q.nd ex)
      (q.q.full.mono (by simp [Incl,labels])) (by omega)
  · exact absent ctx nd (t6_47 q.nd ex)
      (q.q.full.mono (by simp [Incl,labels])) (by omega)
  · exact absent ctx nd (t6_63 q.nd ex)
      (q.q.full.mono (by simp [Incl,labels])) (by omega)

theorem sixDouble (q : Cone F a b c d i j) (ctx : World F L G)
    (nd : J.Nodup) (lo : 2 ≤ J.length) (ex : Exact F s (labels [a,b,c,d,i,j]) (labels J) H) :
    total (price (votes [a,b,c,d,i,j])) H ≤ 0 := by
  let K := box [a,b,c,d,i,j] H
  obtain ⟨f55,f59,f15,f31,f47,f63⟩ := no_top q ctx nd (by omega) ex
  have n := q.nd
  simp at n
  have f29 : flag K 29 = 0 := absent ctx nd (t6_29 q.nd ex)
    (q.q.acd.mono (by simp [Incl,labels])) (by omega)
  have f45 : flag K 45 = 0 := absent ctx nd (t6_45 q.nd ex)
    (q.q.acd.mono (by simp [Incl,labels])) (by omega)
  have f30 : flag K 30 = 0 := absent ctx nd (t6_30 q.nd ex)
    (q.q.bcd.mono (by simp [Incl,labels])) (by omega)
  have f46 : flag K 46 = 0 := absent ctx nd (t6_46 q.nd ex)
    (q.q.bcd.mono (by simp [Incl,labels])) (by omega)
  have f51 : flag K 51 = 0 := absent ctx nd (t6_51 q.nd ex)
    (q.abij ctx) (by omega)
  have f23 : flag K 23 = 0 := absent ctx nd (t6_23 q.nd ex)
    (q.abtu ctx (t:=c) (u:=i) (by simp) (by simp)) (by omega)
  have f27 : flag K 27 = 0 := absent ctx nd (t6_27 q.nd ex)
    (q.abtu ctx (t:=d) (u:=i) (by simp) (by simp)) (by omega)
  have f39 : flag K 39 = 0 := absent ctx nd (t6_39 q.nd ex)
    (q.abtu ctx (t:=c) (u:=j) (by simp) (by simp)) (by omega)
  have f43 : flag K 43 = 0 := absent ctx nd (t6_43 q.nd ex)
    (q.abtu ctx (t:=d) (u:=j) (by simp) (by simp)) (by omega)
  have f61 : flag K 61 = 0 := absent ctx nd (t6_61 q.nd ex)
    (q.q.acd.mono (by simp [Incl,labels])) (by omega)
  have hi : total (price (votes [a,b,c,d,i,j])) H ≤ 2*((gains6 K : Int) - costs6 K) := upper6 q ex
  have le : gains6 K ≤ flag K 53 + flag K 57 := by
    unfold gains6
    dsimp only [K] at *
    omega
  by_cases many : 2 < J.length
  · have f53 : flag K 53 = 0 := absent ctx nd (t6_53 q.nd ex) (q.atij ctx (by simp)) (by omega)
    have f57 : flag K 57 = 0 := absent ctx nd (t6_57 q.nd ex) (q.atij ctx (by simp)) (by omega)
    omega
  have g53 := flag_small K 53
  have g57 := flag_small K 57
  have len : J.length=2 := by omega
  match J with
  | [u,v] =>
    obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr ex.2.1)
    have loss : 2 ≤ costs6 K := by
      unfold costs6
      rcases min_pair_cases ctx.toSystem (by simpa using nd : u ≠ v) (ctx.terms _) ((ex.2.2 _).mp m)
        with empty|⟨x,hx,_,_,ac⟩
      · have c0 := (flag_iff K 0).mpr ((in_zero ex).mpr empty)
        omega
      · simp [labels] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · have := (flag_iff K 1).mpr ((t6_1 q.nd ex).mpr ac)
          omega
        · have := (flag_iff K 2).mpr ((t6_2 q.nd ex).mpr ac)
          omega
        · have := (flag_iff K 4).mpr ((t6_4 q.nd ex).mpr ac)
          omega
        · have := (flag_iff K 8).mpr ((t6_8 q.nd ex).mpr ac)
          omega
        · have := (flag_iff K 16).mpr ((t6_16 q.nd ex).mpr ac)
          omega
        · have := (flag_iff K 32).mpr ((t6_32 q.nd ex).mpr ac)
          omega
    omega
  | [] | [_] | _::_::_::_ => simp at len

#print axioms zero6
#print axioms sixDouble
end
end H7Triangle
