import H7LeafQuadSingle
/-! The two kinds of degree-two layer: empty minimum or forced
singleton. Any missing payment is supplied by a mixed triple. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}

variable {t u v : α}


theorem onlyEdges (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ne : u ≠ v) (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [u,v]) H) :
    let K := box [p,p,a,b,d,t] H
    total (price (votes [p,p,a,b,d,t])) H ≤
      2*((edges K : Int) - (extras K + 3*flag K 0 + flag K 3 : Nat)) := by
  intro K
  obtain ⟨_,_,_,_,_,_,r31,r47,r55,r59,r63⟩ :=
    quadRanks c lp q (by simp [ne] : [u,v].Nodup) ex
  have f31 : flag K 31 = 0 := r31 (by simp)
  have f47 : flag K 47 = 0 := r47 (by simp)
  have f55 : flag K 55 = 0 := r55 (by simp)
  have f59 : flag K 59 = 0 := r59 (by simp)
  have f63 : flag K 63 = 0 := r63 (by simp)
  apply Int.le_trans (upperQ q ex)
  change QuadUpper K ≤ _
  unfold QuadUpper edges extras
  omega

theorem star4 {K : List Nat} (meet : Meet K) (h : 4 ≤ edges K) : 3 ∈ K := by
  have p1 : flag K 15 + flag K 51 ≤ 1 + flag K 3 := paired meet 15 51
  have p2 : flag K 23 + flag K 43 ≤ 1 + flag K 3 := paired meet 23 43
  have p3 : flag K 39 + flag K 27 ≤ 1 + flag K 3 := paired meet 39 27
  have := flag_small K 3
  apply (flag_iff _ _).mp
  unfold edges at h
  omega

theorem star5 {K : List Nat} (meet : Meet K) (h : 5 ≤ edges K) :
    7∈K ∧ (27∈K ∨ 43∈K) := by
  have p1 : flag K 15 + flag K 23 ≤ 1 + flag K 7 := paired meet 15 23
  have p2 : flag K 15 + flag K 39 ≤ 1 + flag K 7 := paired meet 15 39
  have p3 : flag K 23 + flag K 39 ≤ 1 + flag K 7 := paired meet 23 39
  have f7 := flag_small K 7
  have f15 := flag_small K 15
  have f23 := flag_small K 23
  have f39 := flag_small K 39
  have f27 := flag_small K 27
  have f43 := flag_small K 43
  have f51 := flag_small K 51
  unfold edges at h
  simp only [←flag_iff]
  omega

theorem emptyQ (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ne : u ≠ v) (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [u,v]) H)
    (empty : Active F s (labels [p,p,a,b,d,t]) zero (labels [u,v])) :
    total (price (votes [p,p,a,b,d,t])) H ≤ 0 := by
  let K := box [p,p,a,b,d,t] H
  have meet : Meet K := meet_box c ex
  have c0 := (flag_iff K 0).mpr ((in_zero ex).mpr empty)
  apply Int.le_trans (onlyEdges c lp q ne ex)
  change 2*((edges K : Int) - (extras K + 3*flag K 0 + flag K 3 : Nat)) ≤ 0
  by_cases e4 : 4 ≤ edges K
  · have c3 := (flag_iff K 3).mpr (star4 meet e4)
    by_cases e5 : 5 ≤ edges K
    · obtain ⟨px,other⟩ := star5 meet e5
      have n := q.nd
      simp at n
      have c4 : flag K 4 = 1 := by
        apply (flag_iff K 4).mpr
        apply (tagQ_4 q ex).mpr
        have live := (tagQ_7 q ex).mp px
        rcases other with o|o
        · exact stripDouble c lp ne live ((tagQ_27 q ex).mp o)
            (by simp [labels]) (by simp [labels]; grind)
        · exact stripDouble c lp ne live ((tagQ_43 q ex).mp o)
            (by simp [labels]) (by simp [labels]; grind)
      have f15 := flag_small K 15
      have f23 := flag_small K 23
      have f39 := flag_small K 39
      have f27 := flag_small K 27
      have f43 := flag_small K 43
      have f51 := flag_small K 51
      unfold extras edges
      omega
    · omega
  · omega

theorem minimum_a (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ne : u ≠ v) (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [u,v]) H)
    (hit : pair F u v a)
    (ma : Active F s (labels [p,p,a,b,d,t]) (labels [a]) (labels [u,v])) :
    total (price (votes [p,p,a,b,d,t])) H ≤ 0 := by
  let K := box [p,p,a,b,d,t] H
  have n := q.nd
  simp at n
  have c4 := (flag_iff K 4).mpr ((tagQ_4 q ex).mpr ma)
  have must : ∀ W, Active F s (labels [p,p,a,b,d,t]) W (labels [u,v]) → W a :=
    fun _ act => double_forces act (by simp [labels]) hit
  have f27 : flag K 27 = 0 := by
    apply ite_eq_right
    intro m
    have := must _ ((tagQ_27 q ex).mp m)
    simp [labels] at this
    grind
  have f43 : flag K 43 = 0 := by
    apply ite_eq_right
    intro m
    have := must _ ((tagQ_43 q ex).mp m)
    simp [labels] at this
    grind
  have f51 : flag K 51 = 0 := by
    apply ite_eq_right
    intro m
    have := must _ ((tagQ_51 q ex).mp m)
    simp [labels] at this
    grind
  have paired : flag K 15 + flag K 23 ≤ 1 + flag K 12 := by
    have charge : flag K 15 = 1 → flag K 23 = 1 → flag K 12 = 1 := by
      simp only [flag_iff]
      intro m n'
      exact (tagQ_12 q ex).mpr (stripMinimum c lp ne ((tagQ_15 q ex).mp m) hit
        ((tagQ_23 q ex).mp n') (by simp [labels]) (by simp [labels]; grind))
    have := flag_small K 15
    have := flag_small K 23
    omega
  have f39 := flag_small K 39
  apply Int.le_trans (onlyEdges c lp q ne ex)
  change 2*((edges K : Int) - (extras K + 3*flag K 0 + flag K 3 : Nat)) ≤ 0
  unfold edges extras
  omega

theorem doubleQ (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ne : u ≠ v) (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [u,v]) H) :
    total (price (votes [p,p,a,b,d,t])) H ≤ 0 := by
  obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr ex.2.1)
  rcases min_pair_cases c ne q.terms ((ex.2.2 _).mp m) with empty|⟨x,hx,nx,hit,ac⟩
  · exact emptyQ c lp q ne ex empty
  have aux : ∀ y z w, [a,b,d,t].Perm [x,y,z,w] →
      total (price (votes [p,p,a,b,d,t])) H ≤ 0 := by
    intro y z w pr
    have pall := (pr.cons p).cons p
    change Active F s (labels [p,p,a,b,d,t]) (labels [x]) (labels [u,v]) at ac
    rw [permed pall] at ex ac
    rw [vperm pall]
    exact minimum_a c lp (q.permute pr) ne ex hit ac
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e|e|e|e|e
  · exact False.elim (nx (e.symm ▸ lp))
  · exact False.elim (nx (e.symm ▸ lp))
  · subst x; exact aux b d t (List.Perm.refl _)
  · subst x; exact aux a d t (List.Perm.swap b a [d,t])
  · subst x; exact aux a b t (((List.Perm.swap d b [t]).cons a).trans (List.Perm.swap d a [b,t]))
  · subst x
    exact aux a b d ((((List.Perm.swap t d []).cons b).cons a).trans
      (((List.Perm.swap t b [d]).cons a).trans (List.Perm.swap t a [b,d])))

theorem highQ (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (nd : J.Nodup) (ex : Exact F s (labels [p,p,a,b,d,t]) (labels J) H)
    (hi : 3 ≤ J.length) : total (price (votes [p,p,a,b,d,t])) H ≤ 0 := by
  let K := box [p,p,a,b,d,t] H
  obtain ⟨r15,r23,r39,r27,r43,r51,r31,r47,r55,r59,r63⟩ := quadRanks c lp q nd ex
  have f15 : flag K 15 = 0 := r15 (by omega)
  have f23 : flag K 23 = 0 := r23 (by omega)
  have f39 : flag K 39 = 0 := r39 (by omega)
  have f27 : flag K 27 = 0 := r27 (by omega)
  have f43 : flag K 43 = 0 := r43 (by omega)
  have f51 : flag K 51 = 0 := r51 (by omega)
  have f31 : flag K 31 = 0 := r31 (by omega)
  have f47 : flag K 47 = 0 := r47 (by omega)
  have f55 : flag K 55 = 0 := r55 (by omega)
  have f59 : flag K 59 = 0 := r59 (by omega)
  have f63 : flag K 63 = 0 := r63 (by omega)
  apply Int.le_trans (upperQ q ex)
  change QuadUpper K ≤ 0
  unfold QuadUpper
  omega

#print axioms doubleQ
#print axioms highQ
end
end H7Leaf
