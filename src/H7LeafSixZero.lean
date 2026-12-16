import H7LeafSixRanks
/-! Exact pair traces for the strict degree-zero comparison. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}


theorem Defect.two (q : Defect F p a b d i j) (c : System F L G) (lp : Leaf F p)
    (ft : F T) (tp : T p)
    (hx : x∈[a,b,d,i,j]) (hy : y∈[a,b,d,i,j]) (ne : x ≠ y)
    (tx : T x) (ty : T y) : Depth F T 4 := by
  have hx' : x∈[a,b,d] ∨ x∈[i,j] := by simp at hx ⊢; grind
  have hy' : y∈[a,b,d] ∨ y∈[i,j] := by simp at hy ⊢; grind
  have mixed : ∀ z∈[a,b,d], ∀ u∈[i,j], T z → T u → Depth F T 4 := by
    intro z hz u hu tz tu
    obtain ⟨t,tbd,zt⟩ : ∃ t∈[b,d], z∈[a,t] := by
      by_cases k : z=d
      · exact ⟨d,by simp,by simp [k]⟩
      · exact ⟨b,by simp,by simp at hz ⊢; grind⟩
    exact q.overP c lp tbd (J:=[z]) (I:=[u]) (by simpa using zt) (by simp)
      (by simpa using hu) (by simp) ft tp (by simp [tz]) (by simp [tu])
  rcases hx' with hi|hi <;> rcases hy' with hj|hj
  · exact q.q.fr.1.upper c lp (J:=[x,y]) (by simp at hi hj ⊢; grind) (by simp [ne])
      ft tp (by simp [tx,ty])
  · exact mixed _ hi _ hj tx ty
  · exact mixed _ hj _ hi ty tx
  · exact q.overP c lp (t:=b) (J:=[]) (I:=[x,y]) (by simp) (by simp) (by simp)
      (by simp at hi hj ⊢; grind) (by simp [ne]) ft tp (by simp) (by simp [tx,ty])

theorem Defect.pair_zero (q : Defect F p a b d i j) (c : System F L G) (lp : Leaf F p)
    (hx : x∈[a,b,d,i,j]) :
    Active F s (labels [p,a,b,d,i,j]) (labels [p,x]) zero := by
  have ne : p ≠ x := by
    have n := q.nd
    simp at hx n
    grind
  have fp := c.counts.pair ne
  apply empty_index.mpr
  refine ⟨pair F p x,fp,?_⟩
  apply incl_antisymm
  · intro y m
    rcases List.mem_cons.mp m.1 with e|hy
    · simp [labels,e]
    by_cases neq : x=y
    · simp [labels,neq]
    have h := q.two c lp fp (left F p x) hx hy neq (right F p x) m.2
    have := c.pc _ _ ne fp _ h
    omega
  · intro y m
    rcases List.mem_cons.mp m with e|hy
    · subst y; exact ⟨by simp [labels],left F p x⟩
    · have e : y=x := by simpa using hy
      subst y; exact ⟨List.mem_cons_of_mem p hx,right F p x⟩

theorem zero6 (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j)
    (ex : Exact F s (labels [p,a,b,d,i,j]) zero H) :
    total (price (votes [p,a,b,d,i,j])) H < 0 := by
  let K := box [p,a,b,d,i,j] H
  have c0 := (flag_iff K 0).mpr (eq_zero_iff c ex)
  have c1 := (flag_iff K 1).mpr ((tag6_1 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c2 := (flag_iff K 2).mpr ((tag6_2 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c4 := (flag_iff K 4).mpr ((tag6_4 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c8 := (flag_iff K 8).mpr ((tag6_8 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c16 := (flag_iff K 16).mpr ((tag6_16 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c32 := (flag_iff K 32).mpr ((tag6_32 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c3 := (flag_iff K 3).mpr ((tag6_3 q ex).mpr (q.pair_zero c lp (by simp)))
  have c5 := (flag_iff K 5).mpr ((tag6_5 q ex).mpr (q.pair_zero c lp (by simp)))
  have c9 := (flag_iff K 9).mpr ((tag6_9 q ex).mpr (q.pair_zero c lp (by simp)))
  have c17 := (flag_iff K 17).mpr ((tag6_17 q ex).mpr (q.pair_zero c lp (by simp)))
  have c33 := (flag_iff K 33).mpr ((tag6_33 q ex).mpr (q.pair_zero c lp (by simp)))
  have f15 := flag_small K 15
  have f23 := flag_small K 23
  have f39 := flag_small K 39
  have f27 := flag_small K 27
  have f43 := flag_small K 43
  have f51 := flag_small K 51
  have f29 := flag_small K 29
  have f45 := flag_small K 45
  have f54 := flag_small K 54
  have f58 := flag_small K 58
  have f31 := flag_small K 31
  have f47 := flag_small K 47
  have f55 := flag_small K 55
  have f59 := flag_small K 59
  apply Int.lt_of_le_of_lt (upper6 c lp q ex)
  change SixUpper K < 0
  unfold SixUpper
  omega

#print axioms zero6
end
end H7Leaf
