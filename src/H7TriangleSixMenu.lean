import H7TriangleMenu
import H7TriangleSixMap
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

theorem Cone.pay30x4 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 30 ≤ flag K 4 + flag K 6 + flag K 20 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_30 q.nd ex).mp live
  have rp : Rank F [c,d] 3 := q.q.cd.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=c) (y:=b) (z:=i) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=b) (t:=c) (u:=i) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_4 q.nd ex).mpr u0)
  · rw [permed (List.Perm.swap b c [])] at u1
    exact Or.inr (Or.inl ((t6_6 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_20 q.nd ex).mpr u2))

theorem Cone.pay46x4 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 46 ≤ flag K 4 + flag K 6 + flag K 36 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_46 q.nd ex).mp live
  have rp : Rank F [c,d] 3 := q.q.cd.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=c) (y:=b) (z:=j) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=b) (t:=c) (u:=j) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_4 q.nd ex).mpr u0)
  · rw [permed (List.Perm.swap b c [])] at u1
    exact Or.inr (Or.inl ((t6_6 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_36 q.nd ex).mpr u2))

theorem Cone.pay51x2 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 51 ≤ flag K 2 + flag K 18 + flag K 34 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_51 q.nd ex).mp live
  have rp : Rank F [b,a] 3 := q.q.ab.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=b) (y:=i) (z:=j) (by simp [labels]) (by simp [Incl,labels]) rp
    (q.ij.mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_2 q.nd ex).mpr u0)
  · exact Or.inr (Or.inl ((t6_18 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_34 q.nd ex).mpr u2))

theorem Cone.pay53x16 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 53 ≤ flag K 16 + flag K 17 + flag K 20 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_53 q.nd ex).mp live
  have rp : Rank F [i,j] 3 := q.ij.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=i) (y:=a) (z:=c) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=a) (t:=c) (u:=i) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_16 q.nd ex).mpr u0)
  · rw [permed (List.Perm.swap a i [])] at u1
    exact Or.inr (Or.inl ((t6_17 q.nd ex).mpr u1))
  · rw [permed (List.Perm.swap c i [])] at u2
    exact Or.inr (Or.inr ((t6_20 q.nd ex).mpr u2))

theorem Cone.pay53x32 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 53 ≤ flag K 32 + flag K 33 + flag K 36 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_53 q.nd ex).mp live
  have rp : Rank F [j,i] 3 := q.ij.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=j) (y:=a) (z:=c) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=a) (t:=c) (u:=j) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_32 q.nd ex).mpr u0)
  · rw [permed (List.Perm.swap a j [])] at u1
    exact Or.inr (Or.inl ((t6_33 q.nd ex).mpr u1))
  · rw [permed (List.Perm.swap c j [])] at u2
    exact Or.inr (Or.inr ((t6_36 q.nd ex).mpr u2))

theorem Cone.pay23x1 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 23 ≤ flag K 1 + flag K 5 + flag K 17 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_23 q.nd ex).mp live
  have rp : Rank F [a,b] 3 := q.q.ab.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=a) (y:=c) (z:=i) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=a) (t:=c) (u:=i) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_1 q.nd ex).mpr u0)
  · exact Or.inr (Or.inl ((t6_5 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_17 q.nd ex).mpr u2))

theorem Cone.pay27x2 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 27 ≤ flag K 2 + flag K 10 + flag K 18 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_27 q.nd ex).mp live
  have rp : Rank F [b,a] 3 := q.q.ab.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=b) (y:=d) (z:=i) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=b) (t:=d) (u:=i) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_2 q.nd ex).mpr u0)
  · exact Or.inr (Or.inl ((t6_10 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_18 q.nd ex).mpr u2))

theorem Cone.pay39x1 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 39 ≤ flag K 1 + flag K 5 + flag K 33 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_39 q.nd ex).mp live
  have rp : Rank F [a,b] 3 := q.q.ab.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=a) (y:=c) (z:=j) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=a) (t:=c) (u:=j) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_1 q.nd ex).mpr u0)
  · exact Or.inr (Or.inl ((t6_5 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_33 q.nd ex).mpr u2))

theorem Cone.pay43x2 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 43 ≤ flag K 2 + flag K 10 + flag K 34 := by
  intro K
  apply minFlag2
  intro live
  have act := (t6_43 q.nd ex).mp live
  have rp : Rank F [b,a] 3 := q.q.ab.mono (by simp [Incl,labels])
  rcases menu2 ctx act (x:=b) (y:=d) (z:=j) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=b) (t:=d) (u:=j) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels])) with u0|u1|u2
  · exact Or.inl ((t6_2 q.nd ex).mpr u0)
  · exact Or.inr (Or.inl ((t6_10 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr ((t6_34 q.nd ex).mpr u2))

theorem Cone.pay61x8 (q : Cone F a b c d i j) (ctx : World F L G)
    (ex : Exact F s (labels [a,b,c,d,i,j]) (labels [h]) H) :
    let K := box [a,b,c,d,i,j] H
    flag K 61 ≤ flag K 8 + flag K 9 + flag K 24 + flag K 40 := by
  intro K
  apply minFlag3
  intro live
  have act := (t6_61 q.nd ex).mp live
  have rp : Rank F [d,c] 3 := q.q.cd.mono (by simp [Incl,labels])
  rcases menu3 ctx act (x:=d) (y:=a) (z:=i) (w:=j) (by simp [labels]) (by simp [Incl,labels]) rp
    ((q.pairPlus ctx (x:=a) (t:=d) (u:=i) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels]))
    ((q.pairPlus ctx (x:=a) (t:=d) (u:=j) (by simp) (by simp) (by simp)).mono (by simp [Incl,labels]))
    (q.ij.mono (by simp [Incl,labels])) with u0|u1|u2|u3
  · exact Or.inl ((t6_8 q.nd ex).mpr u0)
  · rw [permed (List.Perm.swap a d [])] at u1
    exact Or.inr (Or.inl ((t6_9 q.nd ex).mpr u1))
  · exact Or.inr (Or.inr (Or.inl ((t6_24 q.nd ex).mpr u2)))
  · exact Or.inr (Or.inr (Or.inr ((t6_40 q.nd ex).mpr u3)))

#print axioms Cone.pay61x8
end
end H7Triangle
