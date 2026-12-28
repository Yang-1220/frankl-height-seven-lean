import H7TriangleFiveData
/-! A rank-four triangle and an exterior letter force a positive
double. The strict row is a singleton layer indexed inside the triangle. -/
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


structure Trial (F : Region α → Prop) (M : Region α) (a b c d : α) : Prop where
  fm : F M
  high : ∀ n, Depth F M n → n ≤ 4
  eq : cl F (labels [a,b,c]) = M
  out : ¬ M d
  q : Crown F a b c d

theorem Trial.origin (ctx : World F L G) (fm : F M) (dep : Depth F M 4)
    (high : ∀ n, Depth F M n → n ≤ 4) (nd : [a,b,c].Nodup)
    (eq : cl F (labels [a,b,c]) = M)
    (ab : Rank F [a,b] 3) (bc : Rank F [b,c] 3) (ca : Rank F [c,a] 3)
    (out : ¬M d) : Trial F M a b c d := by
  have mem : Incl (labels [a,b,c]) M := by rw [←eq]; exact extensive F _
  have orig : Rank F [a,b,c] 4 := Rank.of_dep (eq.symm ▸ dep)
  refine ⟨fm,high,eq,out,⟨?_,ab,bc,ca⟩⟩
  refine ⟨?_,orig,?_,?_,?_,?_⟩
  · have no : d ∉ [a,b,c] := fun m => out (mem d m)
    simp at nd no ⊢
    grind
  · exact ab.separate ctx (by simp [Incl,labels]) (by simp) fm
      (incl_trans (by simp [Incl,labels]) mem) out
  · exact ca.separate ctx (by simp [Incl,labels]) (by simp) fm
      (incl_trans (by simp [Incl,labels]) mem) out
  · exact bc.separate ctx (by simp [Incl,labels]) (by simp) fm
      (incl_trans (by simp [Incl,labels]) mem) out
  · exact orig.separate ctx (by simp [Incl,labels]) (by simp) fm mem out

theorem Trial.cycle (q : Trial F M a b c d) : Trial F M b c a d := by
  have e : labels [b,c,a] = labels [a,b,c] := by funext x; simp [labels]; grind
  exact ⟨q.fm,q.high,by rw [e,q.eq],q.out,q.q.cycle⟩

theorem Trial.mem (q : Trial F M a b c d) : Incl (labels [a,b,c]) M := by
  rw [←q.eq]
  exact extensive F _

theorem Trial.other (q : Trial F M a b c d) (ctx : World F L G) (out : ¬ M x) :
    Crown F a b c x := by
  have n := q.q.sq.nd
  have dep := q.q.sq.abc M q.fm q.mem
  exact (Trial.origin ctx q.fm dep q.high (by simp at n ⊢; grind) q.eq
    q.q.ab q.q.bc q.q.ca out).q

theorem Trial.strict_one (q : Trial F M a b c d) (ctx : World F L G)
    (mw : M w) (mx : x∈[a,b,c]) (act : Active F s S (labels [x,d]) (labels [w])) :
    Active F s S (labels [x]) (labels [w]) := by
  have no : ¬ pair F x w d := fun h => q.out (pair_le q.fm (q.mem x mx) mw _ h)
  have ac := single_restrict ctx.toSystem act (x:=x) (by simp [labels])
  have e : proj (labels [x,d]) (pair F x w) = labels [x] := by
    apply incl_antisymm _ (incl_one.mpr ⟨by simp [labels],left F x w⟩)
    intro y hy
    have ne : y ≠ d := fun t => no (t ▸ hy.2)
    simpa [labels,ne] using hy.1
  exact e ▸ ac

theorem Trial.bid (q : Trial F M a b c d) (ctx : World F L G) :
    ∃ s i j H, Bid F a b c d s i j H := by
  have dep := q.q.sq.abc M q.fm q.mem
  obtain ⟨w,mw,out⟩ := extra dep (by simp : [a,b,c].length<4)
  have wd : w ≠ d := fun e => q.out (e ▸ mw)
  have out' : w ∉ [a,b,c,d] := by simp at out ⊢; grind
  apply win ctx q.q.sq (q.q.clean ctx) out'
  intro s fst H ex
  let K := box [a,b,c,d] H
  have f0 := (flag_iff K 0).mpr (presingle ctx.toSystem (ctx.terms _) fst ex)
  have nt : ¬ Active F s (labels [a,b,c,d]) (labels [a,b,c]) (labels [w]) := by
    intro act
    exact off_actual act (by simp : w∈[w]) (q.eq.symm ▸ mw)
  have full : ¬ Active F s (labels [a,b,c,d]) (labels [a,b,c,d]) (labels [w]) := by
    intro act
    have wm : cl F (labels [a,b,c]) w := q.eq.symm ▸ mw
    exact off_actual act (by simp : w∈[w]) (fun T ft on =>
      wm T ft (incl_trans (by simp [Incl,labels]) on))
  have f7 : flag K 7 = 0 := zero_flag fun m => nt ((t4_7 q.q.sq.nd ex).mp m)
  have f15 : flag K 15 = 0 := zero_flag fun m => full ((t4_15 q.q.sq.nd ex).mp m)
  have meet : Meet K := meet_box ctx.toSystem ex
  have c1 : flag K 11 = 1 → flag K 13 = 1 → flag K 1 = 1 := by
    simp only [flag_iff]
    intro hx hy
    exact (t4_1 q.q.sq.nd ex).mpr (q.strict_one ctx mw (by simp)
      ((t4_9 q.q.sq.nd ex).mp (meet 11 hx 13 hy)))
  have c2 : flag K 11 = 1 → flag K 14 = 1 → flag K 2 = 1 := by
    simp only [flag_iff]
    intro hx hy
    exact (t4_2 q.q.sq.nd ex).mpr (q.strict_one ctx mw (by simp)
      ((t4_10 q.q.sq.nd ex).mp (meet 11 hx 14 hy)))
  have c4 : flag K 13 = 1 → flag K 14 = 1 → flag K 4 = 1 := by
    simp only [flag_iff]
    intro hx hy
    exact (t4_4 q.q.sq.nd ex).mpr (q.strict_one ctx mw (by simp)
      ((t4_12 q.q.sq.nd ex).mp (meet 13 hx 14 hy)))
  have := flag_small K 11
  have := flag_small K 13
  have := flag_small K 14
  have z := upper ex
  change total _ H ≤ 2*((triples K + 2*flag K 15 : Nat) - (2*flag K 0 + singles K : Nat) : Int) at z
  unfold triples singles at z
  omega

#print axioms Trial.bid
end
end H7Triangle
