import H7LeafSixSingle
/-! Completion of the arbitrary forcing-triple exclusion. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}

variable {u v : α}

theorem doubleCost6 (c : System F L G) (q : Defect F p a b d i j)
    (ne : u ≠ v) (ex : Exact F s (labels [p,a,b,d,i,j]) (labels [u,v]) H) :
    let K := box [p,a,b,d,i,j] H
    1 ≤ flag K 0 + flag K 1 + flag K 2 + flag K 4 + flag K 8 + flag K 16 + flag K 32 := by
  intro K
  obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr ex.2.1)
  rcases min_pair_cases c ne q.terms ((ex.2.2 _).mp m) with empty|⟨x,hx,_,_,ac⟩
  · have := (flag_iff K 0).mpr ((in_zero ex).mpr empty)
    omega
  · simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · have := (flag_iff K 1).mpr ((tag6_1 q ex).mpr ac)
      omega
    · have := (flag_iff K 2).mpr ((tag6_2 q ex).mpr ac)
      omega
    · have := (flag_iff K 4).mpr ((tag6_4 q ex).mpr ac)
      omega
    · have := (flag_iff K 8).mpr ((tag6_8 q ex).mpr ac)
      omega
    · have := (flag_iff K 16).mpr ((tag6_16 q ex).mpr ac)
      omega
    · have := (flag_iff K 32).mpr ((tag6_32 q ex).mpr ac)
      omega

theorem large6 (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j)
    (nd : J.Nodup) (len : 2 ≤ J.length)
    (ex : Exact F s (labels [p,a,b,d,i,j]) (labels J) H) :
    total (price (votes [p,a,b,d,i,j])) H ≤ 0 := by
  let K := box [p,a,b,d,i,j] H
  obtain ⟨r15,r23,r39,r27,r43,r51,r29,r45,r54,r58,r31,r47,r55,r59⟩ := sixRanks c lp q nd ex
  have f15 : flag K 15 = 0 := r15 (by omega)
  have f23 : flag K 23 = 0 := r23 (by omega)
  have f39 : flag K 39 = 0 := r39 (by omega)
  have f27 : flag K 27 = 0 := r27 (by omega)
  have f43 : flag K 43 = 0 := r43 (by omega)
  have f51 : flag K 51 = 0 := r51 (by omega)
  have f29 : flag K 29 = 0 := r29 (by omega)
  have f45 : flag K 45 = 0 := r45 (by omega)
  have f31 : flag K 31 = 0 := r31 (by omega)
  have f47 : flag K 47 = 0 := r47 (by omega)
  have f55 : flag K 55 = 0 := r55 (by omega)
  have f59 : flag K 59 = 0 := r59 (by omega)
  apply Int.le_trans (upper6 c lp q ex)
  change SixUpper K ≤ 0
  unfold SixUpper
  by_cases hi : 2 < J.length
  · have f54 : flag K 54 = 0 := r54 hi
    have f58 : flag K 58 = 0 := r58 hi
    omega
  have f54 := flag_small K 54
  have f58 := flag_small K 58
  have l : J.length = 2 := by omega
  match J with
  | [u,v] =>
    have h := doubleCost6 c q (by simpa using nd : u ≠ v) ex
    dsimp only [K] at *
    omega
  | [] | [_] | _::_::_::_ => simp at l

theorem no_defect (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j) : False := by
  obtain ⟨s,J,H,fst,nd,ex,pos⟩ :=
    testPositive c (labels [p,a,b,d,i,j]) (votes [p,a,b,d,i,j]) (all_votes _)
      (fun _ _ _ ex => zero6 c lp q ex)
  match J with
  | [] =>
    have e : labels ([] : List α) = zero := by funext z; simp [labels,zero]
    rw [e] at ex
    have := zero6 c lp q ex
    omega
  | [h] => exact Int.not_lt_of_ge (single6 c lp q fst ex) pos
  | _::_::_ => exact Int.not_lt_of_ge (large6 c lp q nd (by simp) ex) pos

/-- The original three labels need not be terminal. -/
theorem no_forced_three (c : System F L G) (lp : Leaf F p) (len : I.length = 3)
    (ind : Independent F p I) : ¬ cl F (labels I) p := by
  intro hit
  obtain ⟨_,_,_,_,_,D⟩ := forced_defect c lp ⟨ind,hit⟩ len
  exact no_defect c lp D

theorem forced_four (c : System F L G) (lp : Leaf F p) :
    ∃ J, J.length = 4 ∧ (∀ t∈J, Terminal F t) ∧ Forced F p J := by
  obtain ⟨J,l,t,f⟩ := forced_three_or_four c lp
  exact ⟨J,l.resolve_left (fun h => no_forced_three c lp h f.1 f.2),t,f⟩

#print axioms no_forced_three
#print axioms forced_four
end
end H7Leaf
