import H7TriangleBid
/-! The first projection of the six-toggle lemma. A "ridge" permits an
unsupported four-set. Labels a,b are the low pair; c,d the high pair. -/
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


structure Ridge (F : Region α → Prop) (a b c d : α) : Prop where
  nd : [a,b,c,d].Nodup
  ab : Rank F [a,b] 3
  cd : Rank F [c,d] 3
  abc : Rank F [a,b,c] 4
  abd : Rank F [a,b,d] 4
  acd : Rank F [a,c,d] 5
  bcd : Rank F [b,c,d] 5
  full : Rank F [a,b,c,d] 6

theorem Ridge.square (q : Ridge F a b c d) : Square F a b c d :=
  ⟨q.nd,q.abc,q.abd,q.acd.shorter (by decide),q.bcd.shorter (by decide),q.full.shorter (by decide)⟩

theorem Ridge.flip (q : Ridge F a b c d) : Ridge F b a c d :=
  ⟨(List.Perm.swap b a [c,d]).nodup_iff.mp q.nd,q.ab.mono (by simp [Incl,labels]),q.cd,
    q.abc.mono (by simp [Incl,labels]),q.abd.mono (by simp [Incl,labels]),q.bcd,q.acd,
    q.full.mono (by simp [Incl,labels])⟩

theorem Ridge.bid (q : Ridge F a b c d) (ctx : World F L G) :
    ∃ s i j H, Bid F a b c d s i j H := by
  have n := q.nd
  simp at n
  have ne : c ≠ d := by grind
  have fd := ctx.counts.pair ne
  have dep := q.cd _ fd (extensive F _)
  obtain ⟨w,cw,out⟩ := extra dep (by simp : [c,d].length < 3)
  have outside : w ∉ [a,b,c,d] := by
    have na := ctx.pairNe ne (q.acd.shorter (by decide : 4 ≤ 5) |>.mono
      (by simp [Incl,labels] : Incl (labels [a,c,d]) (labels [c,d,a])))
    have nb := ctx.pairNe ne (q.bcd.shorter (by decide : 4 ≤ 5) |>.mono
      (by simp [Incl,labels] : Incl (labels [b,c,d]) (labels [c,d,b])))
    change pair F c d w at cw
    simp at out ⊢
    grind
  apply win ctx q.square _ outside
  · intro s fst H ex
    let K := box [a,b,c,d] H
    have meet : Meet K := meet_box ctx.toSystem ex
    have z := upper ex
    change total _ H ≤ 2*((triples K + 2*flag K 15 : Nat) - (2*flag K 0 + singles K : Nat) : Int) at z
    have c0 := (flag_iff K 0).mpr (presingle ctx.toSystem (ctx.terms _) fst ex)
    have no : ∀ V, Active F s (labels [a,b,c,d]) V (labels [w]) → V c → V d → False := by
      intro V act vc vd
      exact off_actual act (by simp : w∈[w]) (fun T ft on => pair_le ft (on _ vc) (on _ vd) _ cw)
    have h13 : flag K 13 = 0 := zero_flag fun m =>
      no _ ((t4_13 q.nd ex).mp m) (by simp [labels]) (by simp [labels])
    have h14 : flag K 14 = 0 := zero_flag fun m =>
      no _ ((t4_14 q.nd ex).mp m) (by simp [labels]) (by simp [labels])
    have h15 : flag K 15 = 0 := zero_flag fun m =>
      no _ ((t4_15 q.nd ex).mp m) (by simp [labels]) (by simp [labels])
    have one : flag K 7 = 1 → flag K 11 = 1 → flag K 1 = 1 := by
      simp only [flag_iff]
      intro h7 h11
      exact (t4_1 q.nd ex).mpr (singleAt ctx ((t4_3 q.nd ex).mp (meet 7 h7 11 h11)) q.ab)
    have := flag_small K 7
    have := flag_small K 11
    unfold triples singles at z
    omega
  · intro s h H ex live
    have := q.full.bound ctx ((t4_15 q.nd ex).mp live) (by simp)
    simp at this

structure Cone (F : Region α → Prop) (a b c d i j : α) : Prop where
  q : Ridge F a b c d
  nd : [a,b,c,d,i,j].Nodup
  hit : pair F i j a
  ij : Rank F [i,j] 3
  act : ∃ s, Active F s (labels [a,b,c,d]) (labels [a,b,c]) (labels [i,j]) ∧
    Active F s (labels [a,b,c,d]) (labels [a,b,d]) (labels [i,j])

theorem Ridge.bidLive (q : Ridge F a b c d) (ctx : World F L G)
    (win : Bid F a b c d s i j H) :
    Active F s (labels [a,b,c,d]) (labels [a,b,c]) (labels [i,j]) ∧
    Active F s (labels [a,b,c,d]) (labels [a,b,d]) (labels [i,j]) := by
  let K := box [a,b,c,d] H
  have more : singles K < triples K := win.more
  have c13 : flag K 13 = 0 := by
    apply zero_flag
    intro m
    have := q.acd.bound ctx ((t4_13 q.nd win.ex).mp m) (by simp [win.ne])
    simp at this
  have c14 : flag K 14 = 0 := by
    apply zero_flag
    intro m
    have := q.bcd.bound ctx ((t4_14 q.nd win.ex).mp m) (by simp [win.ne])
    simp at this
  have pair : 1 ≤ singles K := by
    obtain ⟨x,mx,_,ac⟩ := win.hit ctx
    simp at mx
    unfold singles
    rcases mx with rfl|rfl|rfl|rfl
    · have := (flag_iff K 1).mpr ((t4_1 q.nd win.ex).mpr ac)
      omega
    · have := (flag_iff K 2).mpr ((t4_2 q.nd win.ex).mpr ac)
      omega
    · have := (flag_iff K 4).mpr ((t4_4 q.nd win.ex).mpr ac)
      omega
    · have := (flag_iff K 8).mpr ((t4_8 q.nd win.ex).mpr ac)
      omega
  have := flag_small K 7
  have := flag_small K 11
  unfold triples at more
  exact ⟨(t4_7 q.nd win.ex).mp ((flag_iff K 7).mp (by omega)),
    (t4_11 q.nd win.ex).mp ((flag_iff K 11).mp (by omega))⟩

theorem Ridge.cone (q : Ridge F a b c d) (ctx : World F L G) :
    ∃ x y i j, Cone F x y c d i j := by
  obtain ⟨s,i,j,H,w⟩ := q.bid ctx
  obtain ⟨x,mx,hit,_⟩ := w.hit ctx
  have live := q.bidLive ctx w
  have a1 := double_forces live.1 mx hit
  have a2 := double_forces live.2 mx hit
  have n := q.nd
  have eq : x=a ∨ x=b := by simp [labels] at a1 a2 n; grind
  have ij := w.pair3 ctx hit mx
  rcases eq with e|e
  · subst x; exact ⟨a,b,i,j,q,w.new ctx q.nd,hit,ij,s,live⟩
  · subst x
    have v := w.rotate ctx q.flip.square (List.Perm.swap b a [c,d])
    exact ⟨b,a,i,j,q.flip,v.new ctx q.flip.nd,hit,ij,s,q.flip.bidLive ctx v⟩

#print axioms Ridge.cone
end
end H7Triangle
