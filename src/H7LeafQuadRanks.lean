import H7LeafQuadMap
/-! Total and rank bounds for the weighted quartet test. -/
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


theorem quadPays (q : Quad F p [a,b,d,t])
    (act : Active F s (labels [p,p,a,b,d,t]) W U)
    (pos : 0 < price (votes [p,p,a,b,d,t]) W) :
    encode [p,p,a,b,d,t] W ∈ [15,23,39,27,43,51,31,47,55,59,63] := by
  have imp : W a → W b → W d → W t → W p := by
    obtain ⟨g⟩ := act
    intro wa wb wd wt
    have hit := q.fr.2 _ (g.real ones) (incl_trans (show Incl (labels [a,b,d,t]) W from by
      simp [Incl,labels,wa,wb,wd,wt]) (g.contains ones))
    exact g.trace ones ▸ (show proj (labels [p,p,a,b,d,t]) (g.run ones) p from ⟨by simp [labels],hit⟩)
  by_cases wp : W p <;> by_cases wa : W a <;> by_cases wb : W b <;> by_cases wd : W d <;>
    by_cases wt : W t <;> simp [votes,price,wp,wa,wb,wd,wt,encode,bit] at pos imp ⊢

def QuadUpper (K : List Nat) : Int :=
  ((2 * flag K 15 + (2 * flag K 23 + (2 * flag K 39 + (2 * flag K 27 + (2 * flag K 43 + (2 * flag K 51 + (4 * flag K 31 + (4 * flag K 47 + (4 * flag K 55 + (4 * flag K 59 + (6 * flag K 63 + (0))))))))))) : Nat) : Int) -
  ((6 * flag K 0 + (2 * flag K 3 + (4 * flag K 4 + (4 * flag K 8 + (4 * flag K 16 + (4 * flag K 32 + (2 * flag K 12 + (2 * flag K 20 + (2 * flag K 36 + (2 * flag K 24 + (2 * flag K 40 + (2 * flag K 48 + (0)))))))))))) : Nat) : Int)

theorem upperQ (q : Quad F p [a,b,d,t]) (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    total (price (votes [p,p,a,b,d,t])) H ≤ QuadUpper (box [p,p,a,b,d,t] H) :=
  vote_local ex [15,23,39,27,43,51,31,47,55,59,63] [0,3,4,8,16,32,12,20,36,24,40,48] (by decide)
    (fun _ m => quadPays q ((ex.2.2 _).mp m))

theorem zeroQ (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ex : Exact F s (labels [p,p,a,b,d,t]) zero H) :
    total (price (votes [p,p,a,b,d,t])) H < 0 := by
  let K := box [p,p,a,b,d,t] H
  have c0 := (flag_iff K 0).mpr (eq_zero_iff c ex)
  have c3 := (flag_iff K 3).mpr ((tagQ_3 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c4 := (flag_iff K 4).mpr ((tagQ_4 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c8 := (flag_iff K 8).mpr ((tagQ_8 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c16 := (flag_iff K 16).mpr ((tagQ_16 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c32 := (flag_iff K 32).mpr ((tagQ_32 q ex).mpr (singleton_trace c q.terms (by simp [labels])))
  have c12 := (flag_iff K 12).mpr ((tagQ_12 q ex).mpr (q.pairZero c lp (by simp) (by simp) (by have := q.nd; simp at this; grind)))
  have c20 := (flag_iff K 20).mpr ((tagQ_20 q ex).mpr (q.pairZero c lp (by simp) (by simp) (by have := q.nd; simp at this; grind)))
  have c36 := (flag_iff K 36).mpr ((tagQ_36 q ex).mpr (q.pairZero c lp (by simp) (by simp) (by have := q.nd; simp at this; grind)))
  have c24 := (flag_iff K 24).mpr ((tagQ_24 q ex).mpr (q.pairZero c lp (by simp) (by simp) (by have := q.nd; simp at this; grind)))
  have c40 := (flag_iff K 40).mpr ((tagQ_40 q ex).mpr (q.pairZero c lp (by simp) (by simp) (by have := q.nd; simp at this; grind)))
  have c48 := (flag_iff K 48).mpr ((tagQ_48 q ex).mpr (q.pairZero c lp (by simp) (by simp) (by have := q.nd; simp at this; grind)))
  have f15 := flag_small K 15
  have f23 := flag_small K 23
  have f39 := flag_small K 39
  have f27 := flag_small K 27
  have f43 := flag_small K 43
  have f51 := flag_small K 51
  have f31 := flag_small K 31
  have f47 := flag_small K 47
  have f55 := flag_small K 55
  have f59 := flag_small K 59
  have f63 := flag_small K 63
  apply Int.lt_of_le_of_lt (upperQ q ex)
  change QuadUpper K < 0
  unfold QuadUpper
  omega

theorem quadRanks (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (nd : J.Nodup) (ex : Exact F s (labels [p,p,a,b,d,t]) (labels J) H) :
    (2 < J.length → flag (box [p,p,a,b,d,t] H) 15 = 0) ∧
    (2 < J.length → flag (box [p,p,a,b,d,t] H) 23 = 0) ∧
    (2 < J.length → flag (box [p,p,a,b,d,t] H) 39 = 0) ∧
    (2 < J.length → flag (box [p,p,a,b,d,t] H) 27 = 0) ∧
    (2 < J.length → flag (box [p,p,a,b,d,t] H) 43 = 0) ∧
    (2 < J.length → flag (box [p,p,a,b,d,t] H) 51 = 0) ∧
    (1 < J.length → flag (box [p,p,a,b,d,t] H) 31 = 0) ∧
    (1 < J.length → flag (box [p,p,a,b,d,t] H) 47 = 0) ∧
    (1 < J.length → flag (box [p,p,a,b,d,t] H) 55 = 0) ∧
    (1 < J.length → flag (box [p,p,a,b,d,t] H) 59 = 0) ∧
    (0 < J.length → flag (box [p,p,a,b,d,t] H) 63 = 0) := by
  have n := q.nd
  simp at n
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_15 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 15; omega))
    have dep := q.fr.1.bound c lp (J:=[a,b]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_23 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 23; omega))
    have dep := q.fr.1.bound c lp (J:=[a,d]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_39 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 39; omega))
    have dep := q.fr.1.bound c lp (J:=[a,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_27 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 27; omega))
    have dep := q.fr.1.bound c lp (J:=[b,d]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_43 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 43; omega))
    have dep := q.fr.1.bound c lp (J:=[b,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_51 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 51; omega))
    have dep := q.fr.1.bound c lp (J:=[d,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_31 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 31; omega))
    have dep := q.fr.1.bound c lp (J:=[a,b,d]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_47 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 47; omega))
    have dep := q.fr.1.bound c lp (J:=[a,b,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_55 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 55; omega))
    have dep := q.fr.1.bound c lp (J:=[a,d,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_59 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 59; omega))
    have dep := q.fr.1.bound c lp (J:=[b,d,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tagQ_63 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,p,a,b,d,t] H) 63; omega))
    have dep := q.fr.1.bound c lp (J:=[a,b,d,t]) (by simp <;> grind) (by simp <;> grind)
      live nd (by simp [labels]) (by simp [labels])
    simp only [List.length_cons,List.length_nil] at dep
    omega

#print axioms zeroQ
#print axioms quadRanks
end
end H7Leaf
