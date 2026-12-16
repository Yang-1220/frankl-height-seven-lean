import H7LeafSixMap
/-! Positive catalogue and per-degree exclusions. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}


theorem sixPays (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j)
    (act : Active F s (labels [p,a,b,d,i,j]) W U)
    (pos : 0 < price (votes [p,a,b,d,i,j]) W) :
    encode [p,a,b,d,i,j] W ∈ [15,23,39,27,43,51,29,45,54,58,31,47,55,59] := by
  obtain ⟨g⟩ := act
  have wm := g.contains ones
  have fm := g.real ones
  have back : ∀ x∈[p,a,b,d,i,j], (g.run ones) x → W x :=
    fun _ m e => g.trace ones ▸
      (show proj (labels [p,a,b,d,i,j]) (g.run ones) _ from ⟨m,e⟩)
  have hij : W i → W j → W a := fun wi wj =>
    back a (by simp) (pair_le fm (wm _ wi) (wm _ wj) _ q.hit)
  have habd : W a → W b → W d → W p := by
    intro wa wb wd
    exact back p (by simp) (q.q.fr.2 _ fm (incl_trans
      (show Incl (labels [a,b,d]) W from by simp [Incl,labels,wa,wb,wd]) wm))
  have no : W b → W d → W i → W j → False :=
    fun hb hd hi hj => q.no_all c lp fm (wm _ hb) (wm _ hd) (wm _ hi) (wm _ hj)
  by_cases wp : W p <;> by_cases wa : W a <;> by_cases wb : W b <;> by_cases wd : W d <;>
    by_cases wi : W i <;> by_cases wj : W j <;>
    simp [votes,price,wp,wa,wb,wd,wi,wj,encode,bit] at pos hij habd no ⊢

def SixUpper (K : List Nat) : Int :=
  ((2 * flag K 15 + (2 * flag K 23 + (2 * flag K 39 + (2 * flag K 27 + (2 * flag K 43 + (2 * flag K 51 + (2 * flag K 29 + (2 * flag K 45 + (2 * flag K 54 + (2 * flag K 58 + (4 * flag K 31 + (4 * flag K 47 + (4 * flag K 55 + (4 * flag K 59 + (0)))))))))))))) : Nat) : Int) -
  ((6 * flag K 0 + (4 * flag K 1 + (4 * flag K 2 + (4 * flag K 4 + (4 * flag K 8 + (4 * flag K 16 + (4 * flag K 32 + (2 * flag K 3 + (2 * flag K 5 + (2 * flag K 9 + (2 * flag K 17 + (2 * flag K 33 + (2 * flag K 18 + (2 * flag K 34 + (0)))))))))))))) : Nat) : Int)

theorem upper6 (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j)
    (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    total (price (votes [p,a,b,d,i,j])) H ≤ SixUpper (box [p,a,b,d,i,j] H) :=
  vote_local ex [15,23,39,27,43,51,29,45,54,58,31,47,55,59] [0,1,2,4,8,16,32,3,5,9,17,33,18,34] (by decide)
    (fun _ m => sixPays c lp q ((ex.2.2 _).mp m))

theorem row_bound (c : System F L G) (nd : J.Nodup)
    (act : Active F s S W (labels J)) (dep : ∀ N, F N → Incl W N → Depth F N r) :
    J.length ≤ 6-r := by
  have fw := ((Classical.choice act).branches.base c.good).1
  have := active_bound c nd act (fun _ h => h) (dep _ fw (extensive F W))
  omega

theorem sixRanks (c : System F L G) (lp : Leaf F p) (q : Defect F p a b d i j)
    (nd : J.Nodup) (ex : Exact F s (labels [p,a,b,d,i,j]) (labels J) H) :
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 15 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 23 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 39 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 27 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 43 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 51 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 29 = 0) ∧
    (1 < J.length → flag (box [p,a,b,d,i,j] H) 45 = 0) ∧
    (2 < J.length → flag (box [p,a,b,d,i,j] H) 54 = 0) ∧
    (2 < J.length → flag (box [p,a,b,d,i,j] H) 58 = 0) ∧
    (0 < J.length → flag (box [p,a,b,d,i,j] H) 31 = 0) ∧
    (0 < J.length → flag (box [p,a,b,d,i,j] H) 47 = 0) ∧
    (0 < J.length → flag (box [p,a,b,d,i,j] H) 55 = 0) ∧
    (0 < J.length → flag (box [p,a,b,d,i,j] H) 59 = 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_15 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 15; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.principal c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl b (by simp [labels])) (incl d (by simp [labels]))
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_23 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 23; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.patu c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl b (by simp [labels])) (incl i (by simp [labels])) (by simp) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_39 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 39; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.patu c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl b (by simp [labels])) (incl j (by simp [labels])) (by simp) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_27 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 27; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.patu c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl d (by simp [labels])) (incl i (by simp [labels])) (by simp) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_43 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 43; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.patu c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl d (by simp [labels])) (incl j (by simp [labels])) (by simp) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_51 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 51; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.paij c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl i (by simp [labels])) (incl j (by simp [labels]))
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_29 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 29; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.pbdu c lp fn (incl p (by simp [labels])) (incl b (by simp [labels])) (incl d (by simp [labels])) (incl i (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_45 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 45; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=5)
    intro N fn incl
    exact q.pbdu c lp fn (incl p (by simp [labels])) (incl b (by simp [labels])) (incl d (by simp [labels])) (incl j (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_54 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 54; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=4)
    intro N fn incl
    exact q.atij c fn (incl a (by simp [labels])) (incl b (by simp [labels])) (incl i (by simp [labels])) (incl j (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_58 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 58; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=4)
    intro N fn incl
    exact q.atij c fn (incl a (by simp [labels])) (incl d (by simp [labels])) (incl i (by simp [labels])) (incl j (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_31 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 31; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=6)
    intro N fn incl
    exact q.pabdu c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl b (by simp [labels])) (incl d (by simp [labels])) (incl i (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_47 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 47; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=6)
    intro N fn incl
    exact q.pabdu c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl b (by simp [labels])) (incl d (by simp [labels])) (incl j (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_55 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 55; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=6)
    intro N fn incl
    exact q.patij c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl b (by simp [labels])) (incl i (by simp [labels])) (incl j (by simp [labels])) (by simp)
  · intro gt
    apply Nat.eq_zero_of_not_pos
    intro nz
    have live := (tag6_59 q ex).mp ((flag_iff _ _).mp (by have := flag_small (box [p,a,b,d,i,j] H) 59; omega))
    apply Nat.not_le_of_lt gt
    apply row_bound c nd live (r:=6)
    intro N fn incl
    exact q.patij c lp fn (incl p (by simp [labels])) (incl a (by simp [labels])) (incl d (by simp [labels])) (incl i (by simp [labels])) (incl j (by simp [labels])) (by simp)

#print axioms upper6
#print axioms sixRanks
end
end H7Leaf
