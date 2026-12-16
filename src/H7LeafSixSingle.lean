import H7LeafSixZero
/-! Five disjoint pairings of the ten possible quads suffice in degree one;
no decomposition into singleton minima for the five non-leaf letters. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}


theorem paired {K : List Nat} (meet : Meet K) (x y : Nat) :
    flag K x + flag K y ≤ 1 + flag K (x &&& y) := by
  have hx := flag_small K x
  have hy := flag_small K y
  have h : flag K x = 1 → flag K y = 1 → flag K (x &&& y) = 1 :=
    fun mx my => (flag_iff _ _).mpr (meet x ((flag_iff _ _).mp mx) y ((flag_iff _ _).mp my))
  omega

theorem single6 (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j)
    (fst : First F s (labels [p,a,b,d,i,j]))
    (ex : Exact F s (labels [p,a,b,d,i,j]) (labels [h]) H) :
    total (price (votes [p,a,b,d,i,j])) H ≤ 0 := by
  let K := box [p,a,b,d,i,j] H
  have meet : Meet K := meet_box c ex
  have c0 := (flag_iff K 0).mpr (presingle c q.terms fst ex)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r31,r47,r55,r59⟩ := sixRanks c lp q (by simp : [h].Nodup) ex
  have m31 : flag K 31 = 0 := r31 (by simp)
  have m47 : flag K 47 = 0 := r47 (by simp)
  have m55 : flag K 55 = 0 := r55 (by simp)
  have m59 : flag K 59 = 0 := r59 (by simp)
  apply Int.le_trans (upper6 c lp q ex)
  change SixUpper K ≤ 0
  unfold SixUpper
  by_cases p1 : 1 ∈ K
  · have f1 := (flag_iff K 1).mpr p1
    have h3 : flag K 15 + flag K 51 ≤ 1 + flag K 3 := paired meet 15 51
    have h5 : flag K 23 + flag K 45 ≤ 1 + flag K 5 := paired meet 23 45
    have h34 : flag K 39 + flag K 58 ≤ 1 + flag K 34 := paired meet 39 58
    have h18 : flag K 27 + flag K 54 ≤ 1 + flag K 18 := paired meet 27 54
    have h9 : flag K 43 + flag K 29 ≤ 1 + flag K 9 := paired meet 43 29
    omega
  · have m : ∀ W, Active F s (labels [p,a,b,d,i,j]) W (labels [h]) → W p → False :=
      fun _ act wp => p1 ((tag6_1 q ex).mpr (single_leaf c lp q.terms act wp))
    have m15 : flag K 15 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_15 q ex).mp h') (by simp [labels]))
    have m23 : flag K 23 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_23 q ex).mp h') (by simp [labels]))
    have m39 : flag K 39 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_39 q ex).mp h') (by simp [labels]))
    have m27 : flag K 27 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_27 q ex).mp h') (by simp [labels]))
    have m43 : flag K 43 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_43 q ex).mp h') (by simp [labels]))
    have m51 : flag K 51 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_51 q ex).mp h') (by simp [labels]))
    have m29 : flag K 29 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_29 q ex).mp h') (by simp [labels]))
    have m45 : flag K 45 = 0 :=
      ite_eq_right (fun h' => m _ ((tag6_45 q ex).mp h') (by simp [labels]))
    have h54 := flag_small K 54
    have h58 := flag_small K 58
    omega

#print axioms single6
end
end H7Leaf
