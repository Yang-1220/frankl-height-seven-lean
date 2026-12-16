import H7TriangleFourMap
/-! A common four-coordinate forced-double lemma for two different rank
patterns. No artificial top is counted in the margin identity. -/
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


structure Square (F : Region α → Prop) (a b c d : α) : Prop where
  nd : [a,b,c,d].Nodup
  abc : Rank F [a,b,c] 4
  abd : Rank F [a,b,d] 4
  acd : Rank F [a,c,d] 4
  bcd : Rank F [b,c,d] 4
  full : Rank F [a,b,c,d] 5

def triples (K : List Nat) := flag K 7 + flag K 11 + flag K 13 + flag K 14
def singles (K : List Nat) := flag K 1 + flag K 2 + flag K 4 + flag K 8

theorem charge3 {K : List Nat} (meet : Meet K) (r t u : Nat) :
    flag K r + flag K t + flag K u ≤ 2 + flag K (r &&& t &&& u) := by
  have := charge meet r t
  have := charge meet (r &&& t) u
  omega

theorem net_triples {K : List Nat} (meet : Meet K) : triples K ≤ 2 + singles K := by
  have a : flag K 7 + flag K 11 + flag K 13 ≤ 2 + flag K 1 := charge3 meet 7 11 13
  have b : flag K 7 + flag K 11 + flag K 14 ≤ 2 + flag K 2 := charge3 meet 7 11 14
  have c : flag K 7 + flag K 13 + flag K 14 ≤ 2 + flag K 4 := charge3 meet 7 13 14
  have d : flag K 11 + flag K 13 + flag K 14 ≤ 2 + flag K 8 := charge3 meet 11 13 14
  unfold triples singles
  omega

theorem four_max (K : List Nat) : triples K ≤ 4 := by
  have := flag_small K 7
  have := flag_small K 11
  have := flag_small K 13
  have := flag_small K 14
  unfold triples
  omega

theorem upper (ex : Exact F s (labels [a,b,c,d]) U H) :
    let K := box [a,b,c,d] H
    total (price (votes [a,b,c,d])) H ≤
      2*((triples K + 2*flag K 15 : Nat) - (2*flag K 0 + singles K : Nat) : Int) := by
  intro K
  have v : ∀ W∈H, 0 < price (votes [a,b,c,d]) W → encode [a,b,c,d] W ∈ [7,11,13,14,15] := by
    intro W _ pos
    by_cases ha : W a <;> by_cases hb : W b <;> by_cases hc : W c <;> by_cases hd : W d <;>
      simp [price,votes,ha,hb,hc,hd,encode,bit] at pos ⊢
  have up :
    total (price (votes [a,b,c,d])) H ≤
      ((2 * flag K 7 + (2 * flag K 11 + (2 * flag K 13 + (2 * flag K 14 + (4 * flag K 15 + (0))))) : Nat) : Int) -
      ((4 * flag K 0 + (2 * flag K 1 + (2 * flag K 2 + (2 * flag K 4 + (2 * flag K 8 + (0))))) : Nat) : Int) :=
    vote_local ex [7,11,13,14,15] [0,1,2,4,8] (by decide) v
  unfold triples singles
  omega

theorem zero_four (ctx : World F L G) (sq : Square F a b c d)
    (ex : Exact F s (labels [a,b,c,d]) zero H) :
    total (price (votes [a,b,c,d])) H ≤ 0 := by
  let K := box [a,b,c,d] H
  have h0 := (flag_iff K 0).mpr (eq_zero_iff ctx.toSystem ex)
  have h1 := (flag_iff K 1).mpr ((t4_1 sq.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have h2 := (flag_iff K 2).mpr ((t4_2 sq.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have h4 := (flag_iff K 4).mpr ((t4_4 sq.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have h8 := (flag_iff K 8).mpr ((t4_8 sq.nd ex).mpr
    (singleton_trace ctx.toSystem (ctx.terms _) (by simp [labels])))
  have h15 := flag_small K 15
  have tr := four_max K
  have z := upper ex
  change total _ H ≤ 2*((triples K + 2*flag K 15 : Nat) - (2*flag K 0 + singles K : Nat) : Int) at z
  unfold singles at z
  omega

def CleanFull (F : Region α → Prop) (a b c d : α) :=
  ∀ s h H, Exact F s (labels [a,b,c,d]) (labels [h]) H →
    15 ∈ box [a,b,c,d] H → 4 ≤ singles (box [a,b,c,d] H)

theorem single_four (ctx : World F L G) (clean : CleanFull F a b c d)
    (fst : First F s (labels [a,b,c,d]))
    (ex : Exact F s (labels [a,b,c,d]) (labels [h]) H) :
    total (price (votes [a,b,c,d])) H ≤ 0 := by
  let K := box [a,b,c,d] H
  have h0 := (flag_iff K 0).mpr (presingle ctx.toSystem (ctx.terms _) fst ex)
  have h15 := flag_small K 15
  have tr := four_max K
  have meet : Meet K := meet_box ctx.toSystem ex
  have nt := net_triples meet
  have z := upper ex
  change total _ H ≤ 2*((triples K + 2*flag K 15 : Nat) - (2*flag K 0 + singles K : Nat) : Int) at z
  have cl : flag K 15 = 1 → 4 ≤ singles K := fun f => clean s h H ex ((flag_iff K 15).mp f)
  omega

theorem large_four (ctx : World F L G) (sq : Square F a b c d)
    (nd : J.Nodup) (len : 2 ≤ J.length)
    (ex : Exact F s (labels [a,b,c,d]) (labels J) H)
    (pos : 0 < total (price (votes [a,b,c,d])) H) :
    J.length = 2 ∧ 0 ∉ box [a,b,c,d] H ∧ singles (box [a,b,c,d] H) < triples (box [a,b,c,d] H) := by
  let K := box [a,b,c,d] H
  have h15 : flag K 15 = 0 := by
    apply zero_flag
    intro m
    have := sq.full.bound ctx ((t4_15 sq.nd ex).mp m) nd
    omega
  have meet : Meet K := meet_box ctx.toSystem ex
  have nt := net_triples meet
  have z := upper ex
  change total _ H ≤ 2*((triples K + 2*flag K 15 : Nat) - (2*flag K 0 + singles K : Nat) : Int) at z
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_antisymm _ len
    apply Nat.le_of_not_gt
    intro hi
    have h7 : flag K 7 = 0 := by
      apply zero_flag
      intro m
      have := sq.abc.bound ctx ((t4_7 sq.nd ex).mp m) nd
      omega
    have h11 : flag K 11 = 0 := by
      apply zero_flag
      intro m
      have := sq.abd.bound ctx ((t4_11 sq.nd ex).mp m) nd
      omega
    have h13 : flag K 13 = 0 := by
      apply zero_flag
      intro m
      have := sq.acd.bound ctx ((t4_13 sq.nd ex).mp m) nd
      omega
    have h14 : flag K 14 = 0 := by
      apply zero_flag
      intro m
      have := sq.bcd.bound ctx ((t4_14 sq.nd ex).mp m) nd
      omega
    unfold triples at z
    omega
  · intro m
    have := (flag_iff K 0).mpr m
    omega
  · change singles K < triples K
    omega

structure Bid (F : Region α → Prop) (a b c d : α) (s : Schedule α)
    (i j : α) (H : List (Region α)) : Prop where
  fst : First F s (labels [a,b,c,d])
  ne : i ≠ j
  ex : Exact F s (labels [a,b,c,d]) (labels [i,j]) H
  pos : 0 < total (price (votes [a,b,c,d])) H
  no : 0∉box [a,b,c,d] H
  more : singles (box [a,b,c,d] H) < triples (box [a,b,c,d] H)

theorem qualify (ctx : World F L G) (sq : Square F a b c d)
    (fst : First F s (labels [a,b,c,d])) (ne : i ≠ j)
    (ex : Exact F s (labels [a,b,c,d]) (labels [i,j]) H)
    (pos : 0 < total (price (votes [a,b,c,d])) H) : Bid F a b c d s i j H := by
  obtain ⟨_,no,more⟩ := large_four ctx sq (by simp [ne]) (by simp) ex pos
  exact ⟨fst,ne,ex,pos,no,more⟩

theorem Bid.rotate (q : Bid F a b c d s i j H) (ctx : World F L G)
    (sq : Square F x y z w) (pr : [a,b,c,d].Perm [x,y,z,w]) :
    Bid F x y z w s i j H := by
  have fst := q.fst
  have ex := q.ex
  have pos := q.pos
  rw [permed pr] at fst ex
  rw [vperm pr] at pos
  exact qualify ctx sq fst q.ne ex pos

theorem Bid.hit (q : Bid F a b c d s i j H) (ctx : World F L G) :
    ∃ x, x∈[a,b,c,d] ∧ pair F i j x ∧
      Active F s (labels [a,b,c,d]) (labels [x]) (labels [i,j]) := by
  obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr q.ex.2.1)
  rcases min_pair_cases ctx.toSystem q.ne (ctx.terms _) ((q.ex.2.2 _).mp m)
    with empty|⟨x,mem,_,hit,ac⟩
  · exact False.elim (q.no ((in_zero q.ex).mpr empty))
  · exact ⟨x,mem,hit,ac⟩

theorem Bid.new (q : Bid F a b c d s i j H) (ctx : World F L G)
    (nd : [a,b,c,d].Nodup) : [a,b,c,d,i,j].Nodup := by
  obtain ⟨x,_,_,ac⟩ := q.hit ctx
  have o1 := H7Leaf.exterior q.fst ac (x:=i) (by simp [labels])
  have o2 := H7Leaf.exterior q.fst ac (x:=j) (by simp [labels])
  have ne := q.ne
  simp [labels] at nd o1 o2 ⊢
  grind

theorem Bid.pair3 (q : Bid F a b c d s i j H) (ctx : World F L G)
    (hit : pair F i j x) (mx : x∈[a,b,c,d]) : Rank F [i,j] 3 := by
  obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr q.ex.2.1)
  have act := (q.ex.2.2 _).mp m
  have wx := double_forces act mx hit
  intro T ft on
  have tx := contained ft on x hit
  exact depth_over ctx.toSystem (by simp [q.ne]) act (incl_one.mpr wx) (d_one ctx.toSystem x)
    ft (incl_one.mpr tx) on

theorem win (ctx : World F L G) (sq : Square F a b c d)
    (clean : CleanFull F a b c d)
    (out : w∉[a,b,c,d])
    (bad : ∀ s, First F s (labels [a,b,c,d]) → ∀ H, Exact F s (labels [a,b,c,d]) (labels [w]) H →
      total (price (votes [a,b,c,d])) H < 0) :
    ∃ s i j H, Bid F a b c d s i j H := by
  obtain ⟨s,fst⟩ := schedule_exists F (labels [a,b,c,d]) ctx.all
  have act := terminal_single fst ctx.bot (ctx.family.singles w) (ctx.terms _) out ctx.stars
  obtain ⟨J,H,nd,ex,pos⟩ := positive ctx.toSystem fst (votes [a,b,c,d]) (all_votes _)
    ⟨zero,act⟩ (bad s fst)
  match J with
  | [] =>
    have e : labels ([] : List α) = zero := by funext x; simp [labels,zero]
    rw [e] at ex
    exact False.elim (Int.not_lt_of_ge (zero_four ctx sq ex) pos)
  | [h] => exact False.elim (Int.not_lt_of_ge (single_four ctx clean fst ex) pos)
  | [i,j] => exact ⟨s,i,j,H,qualify ctx sq fst (by simpa using nd) ex pos⟩
  | _::_::_::_ =>
    have := (large_four ctx sq nd (by simp) ex pos).1
    simp at this

#print axioms Bid.hit
#print axioms win
end
end H7Triangle
