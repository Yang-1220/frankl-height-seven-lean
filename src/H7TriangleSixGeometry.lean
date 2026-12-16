import H7TriangleRidge
/-! Closure ranks and strictness certificates for the second projection. -/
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


theorem unique_over (ctx : World F L G) (rank : Rank F I r) (nd : J.Nodup)
    (full : r+J.length=6)
    (u : Active F s S V (labels J)) (v : Active F s S W (labels J))
    (iv : Incl (labels I) V) (iw : Incl (labels I) W) : V = W := by
  obtain ⟨M,fm,vm,onM,backM⟩ := in_actual u
  obtain ⟨N,fn,wn,onN,backN⟩ := in_actual v
  have im : Incl (labels I) M := incl_trans iv vm
  have inn : Incl (labels I) N := incl_trans iw wn
  have fmn := ctx.family.meets _ _ fm fn
  have dep := depth_over ctx.toSystem nd u iv (rank.dep ctx fm im) fmn
    (fun x m => ⟨im x m,inn x m⟩) (fun x m => ⟨onM x m,onN x m⟩)
  have me : (fun x => M x ∧ N x) = M := by
    apply Classical.byContradiction
    intro ne
    have := ctx.cap _ _ (Depth.next dep fm ⟨fun _ h => h.1,ne⟩)
    omega
  have nn : (fun x => M x ∧ N x) = N := by
    apply Classical.byContradiction
    intro ne
    have := ctx.cap _ _ (Depth.next dep fn ⟨fun _ h => h.2,ne⟩)
    omega
  have eq := me.symm.trans nn
  exact incl_antisymm (fun x m => backN x (subset_retained u _ m) (eq ▸ vm x m))
    (fun x m => backM x (subset_retained v _ m) (eq.symm ▸ wn x m))

theorem World.missing (ctx : World F L G)
    (rank : Rank F I 3) (act : Active F s S W (labels [h]))
    (sub : Incl (labels I) W) (wx : W x) :
    ¬ Incl (labels I) (pair F x h) := by
  intro on
  exact bind_active ctx act sub rank on
    (fun e => off_actual act (by simp : h∈[h]) (e ▸ extensive F _ _ wx))

theorem Cone.use (q : Cone F a b c d i j) (mt : t∈[c,d]) :
    ∃ s, Active F s (labels [a,b,c,d]) (labels [a,b,t]) (labels [i,j]) := by
  obtain ⟨s,abc,abd⟩ := q.act
  simp at mt
  exact ⟨s,mt.elim (fun e => e.symm ▸ abc) (fun e => e.symm ▸ abd)⟩

theorem Cone.abt (q : Cone F a b c d i j) (mt : t∈[c,d]) :
    Rank F [a,b,t] 4 := by
  simp at mt
  exact mt.elim (fun e => e.symm ▸ q.q.abc) (fun e => e.symm ▸ q.q.abd)

theorem Cone.abtu (q : Cone F a b c d i j) (ctx : World F L G) (mt : t∈[c,d])
    (mu : u∈[i,j]) : Rank F [a,b,t,u] 5 := by
  obtain ⟨_,act⟩ := q.use mt
  exact (q.abt mt).toggle ctx act (fun _ h => h) (D:=[u]) (by simpa using mu)
    (by simp) (by simp [Incl,labels]) (by simp [Incl,labels])

theorem Cone.abtij (q : Cone F a b c d i j) (ctx : World F L G) (mt : t∈[c,d]) :
    Rank F [a,b,t,i,j] 6 := by
  obtain ⟨_,act⟩ := q.use mt
  have n := q.nd
  exact (q.abt mt).toggle ctx act (fun _ h => h) (D:=[i,j]) (fun _ m => m)
    (by simp at n ⊢; grind) (by simp [Incl,labels]) (by simp [Incl,labels])

theorem Cone.abij (q : Cone F a b c d i j) (ctx : World F L G) :
    Rank F [a,b,i,j] 5 := by
  obtain ⟨_,act,_⟩ := q.act
  have n := q.nd
  exact q.q.ab.toggle ctx act (by simp [Incl,labels]) (D:=[i,j]) (fun _ m => m)
    (by simp at n ⊢; grind) (by simp [Incl,labels]) (by simp [Incl,labels])

theorem Cone.atij (q : Cone F a b c d i j) (ctx : World F L G) (mt : t∈[c,d]) :
    Rank F [a,t,i,j] 4 := by
  obtain ⟨_,act⟩ := q.use mt
  have n := q.nd
  have ne : a≠t := by simp at n mt; grind
  exact (ctx.two ne).toggle ctx act (by simp [Incl,labels]) (D:=[i,j]) (fun _ m => m)
    (by simp at n ⊢; grind) (by simp [Incl,labels]) (by simp [Incl,labels])

theorem Cone.pairPlus (q : Cone F a b c d i j) (ctx : World F L G)
    (mx : x∈[a,b]) (mt : t∈[c,d]) (mu : u∈[i,j]) : Rank F [x,t,u] 3 := by
  obtain ⟨_,act⟩ := q.use mt
  have n := q.nd
  have ne : x≠t := by simp at n mx mt; grind
  exact (ctx.two ne).toggle ctx act (by simp [Incl,labels] at mx ⊢; grind)
    (D:=[u]) (by simpa using mu) (by simp) (by simp [Incl,labels]) (by simp [Incl,labels])

theorem Cone.zeroXY (q : Cone F a b c d i j) (ctx : World F L G)
    (mt : t∈[c,d]) (ne : x≠y) (mx : x∈[a,b,t]) (my : y∈[a,b,t]) :
    Active F s (labels [a,b,c,d,i,j]) (labels [x,y]) zero := by
  obtain ⟨_,act⟩ := q.use mt
  obtain ⟨M,fm,wm,_,back⟩ := in_actual act
  have f := ctx.counts.pair ne
  apply empty_index.mpr
  refine ⟨_,f,?_⟩
  apply incl_antisymm
  · intro z m
    have zxy : pair F x y z := m.2
    have ws : Incl (labels [x,y]) (labels [a,b,t]) := by simp [Incl,labels] at mx my ⊢; grind
    have nz : z∉[i,j] := fun mem => off_actual act mem
      (fun T ft on => contained ft (incl_trans ws on) _ zxy)
    have mz : z∈[a,b,c,d] := by
      have h := m.1
      simp [labels] at h nz ⊢
      grind
    have wz := back _ mz (pair_le fm (wm _ mx) (wm _ my) _ zxy)
    by_cases zx : z=x
    · simp [labels,zx]
    by_cases zy : z=y
    · simp [labels,zy]
    have rank : Rank F [x,y,z] 4 := (q.abt mt).mono (by
      have n := q.nd
      simp [Incl,labels] at n mx my mt wz ⊢
      grind)
    exact False.elim (ctx.pairNe ne rank zxy)
  · intro z hz
    refine ⟨?_,extensive F _ _ hz⟩
    simp [labels] at hz mt mx my ⊢
    grind

theorem Cone.zeroAU (q : Cone F a b c d i j) (ctx : World F L G) (mu : u∈[i,j]) :
    Active F s (labels [a,b,c,d,i,j]) (labels [a,u]) zero := by
  have n := q.nd
  have ne : a≠u := by simp at n mu; grind
  have ij : i≠j := by simp at n; grind
  have f := ctx.counts.pair ne
  have fi := ctx.counts.pair ij
  have inc : Incl (pair F a u) (pair F i j) :=
    pair_le fi q.hit (extensive F (labels [i,j]) u mu)
  obtain ⟨_,act,_⟩ := q.act
  have min := (min_pair_projection ctx.toSystem act).1
  apply empty_index.mpr
  refine ⟨_,f,?_⟩
  apply incl_antisymm
  · intro z m
    have hit : pair F a u z := m.2
    have zt := inc z hit
    by_cases za : z=a
    · simp [labels,za]
    by_cases zu : z=u
    · simp [labels,zu]
    by_cases mz : z∈[i,j]
    · obtain ⟨N,fn,wn,no,others⟩ := (Classical.choice act).branches.off z mz
      exact False.elim (no (pair_le fn (wn a (by simp [labels])) (others u mu (Ne.symm zu)) _ hit))
    have z0 : z∈[a,b,c,d] := by
      have m0 := m.1
      simp [labels] at m0 mz ⊢
      grind
    have sub : Incl (labels [a,z]) (proj (labels [a,b,c,d]) (pair F i j)) := by
      intro h mh
      simp [labels] at mh
      rcases mh with rfl|rfl
      · exact ⟨by simp [labels],q.hit⟩
      · exact ⟨z0,zt⟩
    have h := min_double ctx.toSystem ij min sub
      (termPair ctx.toSystem (ctx.term z) (Ne.symm za)) (fun x hx => (sub x hx).2)
    omega
  · intro z hz
    refine ⟨?_,extensive F _ _ hz⟩
    simp [labels] at hz mu ⊢
    grind

#print axioms unique_over
#print axioms Cone.zeroXY
#print axioms Cone.zeroAU
end
end H7Triangle
