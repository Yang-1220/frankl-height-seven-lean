import H7LeafFourMap

/-! Exact four-letter comparison: a positive layer must be a double
with a forced isolate and two distinct triples through the leaf. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}


def four (p a b d : α) := [p,a,b,d]

theorem triPays (q : Tri F p a b d) (act : Active F s (labels [p,a,b,d]) W U)
    (pos : 0 < price (votes [p,a,b,d]) W) : encode [p,a,b,d] W ∈ [7,11,13,15] := by
  have imp : W a → W b → W d → W p := by
    obtain ⟨g⟩ := act
    intro wa wb wd
    have hit := q.fr.2 _ (g.real ones) (incl_trans (show Incl (labels [a,b,d]) W from by
      simp [Incl,labels,wa,wb,wd]) (g.contains ones))
    exact g.trace ones ▸ (show proj (labels [p,a,b,d]) (g.run ones) p from ⟨by simp [labels],hit⟩)
  by_cases wp : W p <;> by_cases wa : W a <;> by_cases wb : W b <;> by_cases wd : W d <;>
    simp [votes,price,wp,wa,wb,wd,encode,bit] at pos imp ⊢

def FourUpper (K : List Nat) : Int :=
  ((2 * flag K 7 + (2 * flag K 11 + (2 * flag K 13 + (4 * flag K 15 + 0))) : Nat) : Int) -
  ((4 * flag K 0 + (2 * flag K 1 + (2 * flag K 2 + (2 * flag K 4 + (2 * flag K 8 + 0)))) : Nat) : Int)

theorem upper4 (q : Tri F p a b d) (ex : Exact F s (labels [p,a,b,d]) U H) :
    total (price (votes [p,a,b,d])) H ≤ FourUpper (box [p,a,b,d] H) :=
  vote_local ex [7,11,13,15] [0,1,2,4,8] (by decide)
    (fun _ m => triPays q ((ex.2.2 _).mp m))

theorem zero4 (c : System F L G) (q : Tri F p a b d)
    (ex : Exact F s (labels [p,a,b,d]) zero H) :
    total (price (votes [p,a,b,d])) H < 0 := by
  let K := box [p,a,b,d] H
  have c0 := (flag_iff K 0).mpr (eq_zero_iff c ex)
  have c1 := (flag_iff K 1).mpr ((tag4_1 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c2 := (flag_iff K 2).mpr ((tag4_2 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c4 := (flag_iff K 4).mpr ((tag4_4 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c8 := (flag_iff K 8).mpr ((tag4_8 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  apply Int.lt_of_le_of_lt (upper4 q ex)
  change FourUpper K < 0
  have h7 := flag_small K 7
  have h11 := flag_small K 11
  have h13 := flag_small K 13
  have h15 := flag_small K 15
  unfold FourUpper
  omega

theorem single4 (c : System F L G) (lp : Leaf F p) (q : Tri F p a b d)
    (fst : First F s (labels [p,a,b,d]))
    (ex : Exact F s (labels [p,a,b,d]) (labels [h]) H) :
    total (price (votes [p,a,b,d])) H ≤ 0 := by
  let K := box [p,a,b,d] H
  have c0 := (flag_iff K 0).mpr (presingle c q.terms fst ex)
  have nd := q.nd
  simp [List.nodup_cons] at nd
  have meet : Meet K := meet_box c ex
  have p7 : 7∈K → 1∈K :=
    fun h => (tag4_1 q ex).mpr (single_leaf c lp q.terms ((tag4_7 q ex).mp h) (by simp [labels]))
  have p11 : 11∈K → 1∈K :=
    fun h => (tag4_1 q ex).mpr (single_leaf c lp q.terms ((tag4_11 q ex).mp h) (by simp [labels]))
  have p13 : 13∈K → 1∈K :=
    fun h => (tag4_1 q ex).mpr (single_leaf c lp q.terms ((tag4_13 q ex).mp h) (by simp [labels]))
  have pa : 7∈K → 11∈K → 2∈K := fun x y =>
    (tag4_2 q ex).mpr (single_isolate c lp (q.terms a (by simp)) (by grind)
      ((tag4_3 q ex).mp (meet 7 x 11 y)))
  have pb : 7∈K → 13∈K → 4∈K := fun x y =>
    (tag4_4 q ex).mpr (single_isolate c lp (q.terms b (by simp)) (by grind)
      ((tag4_5 q ex).mp (meet 7 x 13 y)))
  have pd : 11∈K → 13∈K → 8∈K := fun x y =>
    (tag4_8 q ex).mpr (single_isolate c lp (q.terms d (by simp)) (by grind)
      ((tag4_9 q ex).mp (meet 11 x 13 y)))
  apply Int.le_trans (upper4 q ex)
  change FourUpper K ≤ 0
  have h15 := flag_small K 15
  have b7 := flag_small K 7
  have b11 := flag_small K 11
  have b13 := flag_small K 13
  simp only [←flag_iff] at p7 p11 p13 pa pb pd
  unfold FourUpper
  omega

theorem fourRanks (c : System F L G) (lp : Leaf F p) (q : Tri F p a b d)
    (nd : J.Nodup) (ex : Exact F s (labels [p,a,b,d]) (labels J) H) :
    (flag (box [p,a,b,d] H) 7 = 1 → J.length ≤ 2) ∧
    (flag (box [p,a,b,d] H) 11 = 1 → J.length ≤ 2) ∧
    (flag (box [p,a,b,d] H) 13 = 1 → J.length ≤ 2) ∧
    (flag (box [p,a,b,d] H) 15 = 1 → J.length ≤ 1) := by
  simp only [flag_iff,tag4_7 q ex,tag4_11 q ex,tag4_13 q ex,tag4_15 q ex]
  have n := q.nd
  simp at n
  refine ⟨?_,?_,?_,?_⟩
  · intro act
    have h := q.fr.1.bound c lp (J:=[a,b]) (by simp <;> grind) (by simp <;> grind) act nd
      (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at h
    omega
  · intro act
    have h := q.fr.1.bound c lp (J:=[a,d]) (by simp <;> grind) (by simp <;> grind) act nd
      (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at h
    omega
  · intro act
    have h := q.fr.1.bound c lp (J:=[b,d]) (by simp <;> grind) (by simp <;> grind) act nd
      (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at h
    omega
  · intro act
    have h := q.fr.1.bound c lp (J:=[a,b,d]) (fun _ k => k) q.fr.1.nd act nd
      (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at h
    omega

theorem double4 (c : System F L G) (lp : Leaf F p) (q : Tri F p a b d)
    (fst : First F s (labels [p,a,b,d]))
    (nd : J.Nodup) (ex : Exact F s (labels [p,a,b,d]) (labels J) H)
    (positive : 0 < total (price (votes [p,a,b,d])) H) :
    J.length = 2 ∧ ¬ Active F s (labels [p,a,b,d]) zero (labels J) := by
  have lo : 2 ≤ J.length := by
    match J with
    | [] =>
      have e : labels ([] : List α) = zero := by funext x; simp [labels,zero]
      rw [e] at ex
      have := zero4 c q ex
      omega
    | [h] =>
      have := single4 c lp q fst ex
      omega
    | _::_::_ => simp
  let K := box [p,a,b,d] H
  have meet : Meet K := meet_box c ex
  have common : 7 ∈ K → 11 ∈ K → 13 ∈ K → 1 ∈ K :=
    fun x y z => meet 3 (meet 7 x 11 y) 13 z
  simp only [←flag_iff] at common
  have pos : 0 < FourUpper K := Int.lt_of_lt_of_le positive (upper4 q ex)
  obtain ⟨r7,r11,r13,r15⟩ := fourRanks c lp q nd ex
  have h7 := flag_small K 7
  have h11 := flag_small K 11
  have h13 := flag_small K 13
  have h15 := flag_small K 15
  unfold FourUpper at pos
  dsimp only [K] at *
  constructor
  · omega
  · intro yes
    have := (flag_iff _ 0).mpr ((in_zero ex).mpr yes)
    omega

#print axioms double4
end
end H7Leaf
