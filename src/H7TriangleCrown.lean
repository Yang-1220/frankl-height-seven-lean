import H7TriangleSix

/-! Active rank-five four-sets above a peripheral rank-three triangle pay
all four singleton traces. The retained set need not equal the four-set. -/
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


structure Crown (F : Region α → Prop) (a b c d : α) : Prop where
  sq : Square F a b c d
  ab : Rank F [a,b] 3
  bc : Rank F [b,c] 3
  ca : Rank F [c,a] 3

theorem Crown.cycle (q : Crown F a b c d) : Crown F b c a d := by
  refine ⟨⟨?_,q.sq.abc.mono (by simp [Incl,labels]),q.sq.bcd,
    q.sq.abd.mono (by simp [Incl,labels]),q.sq.acd.mono (by simp [Incl,labels]),
    q.sq.full.mono (by simp [Incl,labels])⟩,q.bc,q.ca,q.ab⟩
  have n := q.sq.nd
  simp at n ⊢
  grind

theorem Rank.adjoin (q : Rank F I r) (ctx : World F L G)
    (act : Active F s S W (labels [h]))
    (sub : Incl (labels I) W) (jh : h ∈ J)
    (enough : ∀ T, F T → Incl (labels J) T → Incl (labels I) T) : Rank F J (r+1) := by
  intro T ft on
  have it := enough T ft on
  exact depth_over ctx.toSystem (by simp) act sub (q.dep ctx ft it) ft it (by simp [on _ jh])

theorem Crown.cross (q : Crown F a b c d) (ctx : World F L G)
    (act : Active F s S (labels [a,b,c,d]) (labels [h]))
    (mx : x∈[a,d]) (ha : pair F x h a) (hd : pair F x h d) : False := by
  have n := q.sq.nd
  have out : h ∉ [a,b,c,d] :=
    fun m => off_actual act (by simp : h∈[h]) (extensive F _ h m)
  simp at n out mx
  have nat : a≠d := by grind
  have forceAD : ∀ T, F T → T x → T h → T a ∧ T d :=
    fun T ft tx th => ⟨pair_le ft tx th a ha,pair_le ft tx th d hd⟩
  apply no_ridge ctx (a:=b) (b:=c) (c:=x) (d:=h)
  refine ⟨by simp; grind,q.bc,?_,?_,?_,?_,?_,?_⟩
  · apply (ctx.two nat).adjoin ctx act (by simp [Incl,labels]) (by simp)
    intro T ft on
    simpa [Incl,labels] using forceAD T ft (on x (by simp [labels])) (on h (by simp [labels]))
  · rcases mx with e|e
    · subst x; exact q.sq.abc.mono (by simp [Incl,labels])
    · subst x; exact q.sq.bcd
  · exact q.bc.adjoin ctx act (by simp [Incl,labels]) (by simp)
      (fun _ _ on => incl_trans (by simp [Incl,labels]) on)
  · apply q.sq.abd.adjoin ctx act (by simp [Incl,labels]) (by simp)
    intro T ft on
    obtain ⟨ta,td⟩ := forceAD T ft (on x (by simp [labels])) (on h (by simp [labels]))
    simp [Incl,labels,ta,td,on b (by simp [labels])]
  · apply q.sq.acd.adjoin ctx act (by simp [Incl,labels]) (by simp)
    intro T ft on
    obtain ⟨ta,td⟩ := forceAD T ft (on x (by simp [labels])) (on h (by simp [labels]))
    simp [Incl,labels,ta,td,on c (by simp [labels])]
  · apply q.sq.full.adjoin ctx act (fun _ m => m) (by simp)
    intro T ft on
    obtain ⟨ta,td⟩ := forceAD T ft (on x (by simp [labels])) (on h (by simp [labels]))
    simp [Incl,labels,ta,td,on b (by simp [labels]),on c (by simp [labels])]

theorem cycle4 : labels [a,b,c,d] = labels [b,c,a,d] := by
  funext x
  simp [labels]
  grind

theorem Crown.separate (q : Crown F a b c d) (ctx : World F L G)
    (act : Active F s S (labels [a,b,c,d]) (labels [h]))
    (mx : x∈[a,b,c,d]) (my : y∈[a,b,c,d]) (ne : y≠x) : ¬ pair F x h y := by
  have act' := act
  rw [cycle4] at act'
  have act'' := act'
  rw [cycle4] at act''
  intro hy
  have hx := left F x h
  have ab : ¬ (pair F x h a ∧ pair F x h b) := by
    intro hit
    exact ctx.missing q.ab act (by simp [Incl,labels]) mx (by simp [Incl,labels,hit.1,hit.2])
  have bc : ¬ (pair F x h b ∧ pair F x h c) := by
    intro hit
    exact ctx.missing q.bc act (by simp [Incl,labels]) mx (by simp [Incl,labels,hit.1,hit.2])
  have ca : ¬ (pair F x h c ∧ pair F x h a) := by
    intro hit
    exact ctx.missing q.ca act (by simp [Incl,labels]) mx (by simp [Incl,labels,hit.1,hit.2])
  have ad := q.cross ctx act (x:=x)
  have bd := q.cycle.cross ctx act' (x:=x)
  have cd := q.cycle.cycle.cross ctx act'' (x:=x)
  simp at mx my ad bd cd
  grind

theorem Crown.allOnes (q : Crown F a b c d) (ctx : World F L G)
    (act : Active F s S (labels [a,b,c,d]) (labels [h]))
    (mx : x∈[a,b,c,d]) : Active F s S (labels [x]) (labels [h]) := by
  have ac := single_restrict ctx.toSystem act mx
  have eq : proj (labels [a,b,c,d]) (pair F x h) = labels [x] := by
    apply incl_antisymm _ (incl_one.mpr ⟨mx,left F x h⟩)
    intro y hy
    have eq : y=x := Classical.byContradiction fun n => q.separate ctx act mx hy.1 n hy.2
    simp [labels,eq]
  exact eq ▸ ac

theorem Crown.clean (q : Crown F a b c d) (ctx : World F L G) : CleanFull F a b c d := by
  intro s h H ex m
  let K := box [a,b,c,d] H
  have act := (t4_15 q.sq.nd ex).mp m
  have f1 := (flag_iff K 1).mpr ((t4_1 q.sq.nd ex).mpr (q.allOnes ctx act (by simp)))
  have f2 := (flag_iff K 2).mpr ((t4_2 q.sq.nd ex).mpr (q.allOnes ctx act (by simp)))
  have f4 := (flag_iff K 4).mpr ((t4_4 q.sq.nd ex).mpr (q.allOnes ctx act (by simp)))
  have f8 := (flag_iff K 8).mpr ((t4_8 q.sq.nd ex).mpr (q.allOnes ctx act (by simp)))
  change 4 ≤ singles K
  unfold singles
  omega

#print axioms Crown.clean
end
end H7Triangle
