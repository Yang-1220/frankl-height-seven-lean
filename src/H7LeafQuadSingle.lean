import H7LeafQuadRanks
/-! Oriented K4 accounting for the single layers of the quartet test.
The chosen center has no edge bill. The other three vertices receive
the three spokes and a directed triangle, two claims each. -/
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


theorem edgeCharge {K : List Nat} {e x y : Nat}
    (choice : e∈K → x∈K ∨ y∈K) : flag K e ≤ flag K x + flag K y := by
  have := flag_small K e
  simp only [←flag_iff] at choice
  omega

def edges (K : List Nat) := flag K 15 + flag K 23 + flag K 39 + flag K 27 + flag K 43 + flag K 51

def extras (K : List Nat) :=
  2 * (flag K 4 + flag K 8 + flag K 16 + flag K 32) + flag K 12 + flag K 20 + flag K 36 + flag K 24 + flag K 40 + flag K 48

theorem orient (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [h]) H) :
    let K := box [p,p,a,b,d,t] H
    edges K + 2*flag K 4 ≤ extras K ∧
    edges K + 2*flag K 8 ≤ extras K ∧
    edges K + 2*flag K 16 ≤ extras K ∧
    edges K + 2*flag K 32 ≤ extras K := by
  intro K
  have n := q.nd
  simp at n
  have h15x4 : flag K 15 ≤ flag K 4 + flag K 12 := by
    apply edgeCharge
    intro f
    have live := (tagQ_15 q ex).mp f
    rcases singleEdge c lp (q.terms a (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_4 q ex).mpr small)
    · exact Or.inr ((tagQ_12 q ex).mpr pair)
  have h15x8 : flag K 15 ≤ flag K 8 + flag K 12 := by
    apply edgeCharge
    intro f
    have live := (tagQ_15 q ex).mp f
    have eq := permed (List.Perm.swap b a [])
    rw [permed ((List.Perm.swap b a []).cons p)] at live
    rcases singleEdge c lp (q.terms b (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_8 q ex).mpr small)
    · rw [←eq] at pair
      exact Or.inr ((tagQ_12 q ex).mpr pair)
  have h23x4 : flag K 23 ≤ flag K 4 + flag K 20 := by
    apply edgeCharge
    intro f
    have live := (tagQ_23 q ex).mp f
    rcases singleEdge c lp (q.terms a (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_4 q ex).mpr small)
    · exact Or.inr ((tagQ_20 q ex).mpr pair)
  have h23x16 : flag K 23 ≤ flag K 16 + flag K 20 := by
    apply edgeCharge
    intro f
    have live := (tagQ_23 q ex).mp f
    have eq := permed (List.Perm.swap d a [])
    rw [permed ((List.Perm.swap d a []).cons p)] at live
    rcases singleEdge c lp (q.terms d (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_16 q ex).mpr small)
    · rw [←eq] at pair
      exact Or.inr ((tagQ_20 q ex).mpr pair)
  have h39x4 : flag K 39 ≤ flag K 4 + flag K 36 := by
    apply edgeCharge
    intro f
    have live := (tagQ_39 q ex).mp f
    rcases singleEdge c lp (q.terms a (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_4 q ex).mpr small)
    · exact Or.inr ((tagQ_36 q ex).mpr pair)
  have h39x32 : flag K 39 ≤ flag K 32 + flag K 36 := by
    apply edgeCharge
    intro f
    have live := (tagQ_39 q ex).mp f
    have eq := permed (List.Perm.swap t a [])
    rw [permed ((List.Perm.swap t a []).cons p)] at live
    rcases singleEdge c lp (q.terms t (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_32 q ex).mpr small)
    · rw [←eq] at pair
      exact Or.inr ((tagQ_36 q ex).mpr pair)
  have h27x8 : flag K 27 ≤ flag K 8 + flag K 24 := by
    apply edgeCharge
    intro f
    have live := (tagQ_27 q ex).mp f
    rcases singleEdge c lp (q.terms b (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_8 q ex).mpr small)
    · exact Or.inr ((tagQ_24 q ex).mpr pair)
  have h27x16 : flag K 27 ≤ flag K 16 + flag K 24 := by
    apply edgeCharge
    intro f
    have live := (tagQ_27 q ex).mp f
    have eq := permed (List.Perm.swap d b [])
    rw [permed ((List.Perm.swap d b []).cons p)] at live
    rcases singleEdge c lp (q.terms d (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_16 q ex).mpr small)
    · rw [←eq] at pair
      exact Or.inr ((tagQ_24 q ex).mpr pair)
  have h43x8 : flag K 43 ≤ flag K 8 + flag K 40 := by
    apply edgeCharge
    intro f
    have live := (tagQ_43 q ex).mp f
    rcases singleEdge c lp (q.terms b (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_8 q ex).mpr small)
    · exact Or.inr ((tagQ_40 q ex).mpr pair)
  have h43x32 : flag K 43 ≤ flag K 32 + flag K 40 := by
    apply edgeCharge
    intro f
    have live := (tagQ_43 q ex).mp f
    have eq := permed (List.Perm.swap t b [])
    rw [permed ((List.Perm.swap t b []).cons p)] at live
    rcases singleEdge c lp (q.terms t (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_32 q ex).mpr small)
    · rw [←eq] at pair
      exact Or.inr ((tagQ_40 q ex).mpr pair)
  have h51x16 : flag K 51 ≤ flag K 16 + flag K 48 := by
    apply edgeCharge
    intro f
    have live := (tagQ_51 q ex).mp f
    rcases singleEdge c lp (q.terms d (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_16 q ex).mpr small)
    · exact Or.inr ((tagQ_48 q ex).mpr pair)
  have h51x32 : flag K 51 ≤ flag K 32 + flag K 48 := by
    apply edgeCharge
    intro f
    have live := (tagQ_51 q ex).mp f
    have eq := permed (List.Perm.swap t d [])
    rw [permed ((List.Perm.swap t d []).cons p)] at live
    rcases singleEdge c lp (q.terms t (by simp)) (by grind) live with small|pair
    · exact Or.inl ((tagQ_32 q ex).mpr small)
    · rw [←eq] at pair
      exact Or.inr ((tagQ_48 q ex).mpr pair)
  unfold edges extras
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem centered (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [h]) H) :
    let K := box [p,p,a,b,d,t] H
    (31 ∈ K → 47 ∈ K → 55 ∈ K → 7 ∈ K ∧ 4 ∈ K) ∧
    (31 ∈ K → 47 ∈ K → 59 ∈ K → 11 ∈ K ∧ 8 ∈ K) ∧
    (31 ∈ K → 55 ∈ K → 59 ∈ K → 19 ∈ K ∧ 16 ∈ K) ∧
    (47 ∈ K → 55 ∈ K → 59 ∈ K → 35 ∈ K ∧ 32 ∈ K) := by
  intro K
  have n := q.nd
  simp at n
  have meet : Meet K := meet_box c ex
  refine ⟨?_,?_,?_,?_⟩
  · intro a1 a2 a3
    have live : 7 ∈ K := meet 15 (meet 31 a1 47 a2) 55 a3
    exact ⟨live,(tagQ_4 q ex).mpr (single_isolate c lp (q.terms a (by simp))
      (by grind) ((tagQ_7 q ex).mp live))⟩
  · intro a1 a2 a3
    have live : 11 ∈ K := meet 15 (meet 31 a1 47 a2) 59 a3
    exact ⟨live,(tagQ_8 q ex).mpr (single_isolate c lp (q.terms b (by simp))
      (by grind) ((tagQ_11 q ex).mp live))⟩
  · intro a1 a2 a3
    have live : 19 ∈ K := meet 23 (meet 31 a1 55 a2) 59 a3
    exact ⟨live,(tagQ_16 q ex).mpr (single_isolate c lp (q.terms d (by simp))
      (by grind) ((tagQ_19 q ex).mp live))⟩
  · intro a1 a2 a3
    have live : 35 ∈ K := meet 39 (meet 47 a1 55 a2) 59 a3
    exact ⟨live,(tagQ_32 q ex).mpr (single_isolate c lp (q.terms t (by simp))
      (by grind) ((tagQ_35 q ex).mp live))⟩

theorem allTriads (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [h]) H) :
    let K := box [p,p,a,b,d,t] H
    31 ∈ K → 47 ∈ K → 55 ∈ K → 59 ∈ K → 10 ≤ extras K := by
  intro K m31 m47 m55 m59
  have n := q.nd
  simp at n
  have meet : Meet K := meet_box c ex
  obtain ⟨c4,c8,c16,c32⟩ := centered c lp q ex
  obtain ⟨p4,s4⟩ := c4 m31 m47 m55
  have f4 := (flag_iff K 4).mpr s4
  obtain ⟨p8,s8⟩ := c8 m31 m47 m59
  have f8 := (flag_iff K 8).mpr s8
  obtain ⟨p16,s16⟩ := c16 m31 m55 m59
  have f16 := (flag_iff K 16).mpr s16
  obtain ⟨p32,s32⟩ := c32 m47 m55 m59
  have f32 := (flag_iff K 32).mpr s32
  have f12 := (flag_iff K 12).mpr ((tagQ_12 q ex).mpr
    (stripSingle c lp (by grind) (by grind) (by grind)
      ((tagQ_15 q ex).mp (meet 31 m31 47 m47))
      ((tagQ_7 q ex).mp p4) ((tagQ_11 q ex).mp p8)))
  have f48 := (flag_iff K 48).mpr ((tagQ_48 q ex).mpr
    (stripSingle c lp (by grind) (by grind) (by grind)
      ((tagQ_51 q ex).mp (meet 55 m55 59 m59))
      ((tagQ_19 q ex).mp p16) ((tagQ_35 q ex).mp p32)))
  unfold extras
  omega

def triads (K : List Nat) := flag K 31 + flag K 47 + flag K 55 + flag K 59

theorem edge_budget (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [h]) H) :
    let K := box [p,p,a,b,d,t] H
    edges K + 2*triads K ≤ extras K + 4 := by
  intro K
  obtain ⟨r4,r8,r16,r32⟩ := orient c lp q ex
  change edges K + 2*flag K 4 ≤ extras K at r4
  change edges K + 2*flag K 8 ≤ extras K at r8
  change edges K + 2*flag K 16 ≤ extras K at r16
  change edges K + 2*flag K 32 ≤ extras K at r32
  have m31 := flag_small K 31
  have m47 := flag_small K 47
  have m55 := flag_small K 55
  have m59 := flag_small K 59
  by_cases hi : 4 ≤ triads K
  · have k := hi
    unfold triads at k
    have extra : 10 ≤ extras K := allTriads c lp q ex
      ((flag_iff K 31).mp (by omega))
      ((flag_iff K 47).mp (by omega))
      ((flag_iff K 55).mp (by omega))
      ((flag_iff K 59).mp (by omega))
    have small : edges K ≤ 6 := by
      have f15 := flag_small K 15
      have f23 := flag_small K 23
      have f39 := flag_small K 39
      have f27 := flag_small K 27
      have f43 := flag_small K 43
      have f51 := flag_small K 51
      unfold edges
      omega
    unfold triads
    omega
  by_cases lo : triads K ≤ 2
  · omega
  obtain ⟨c4,c8,c16,c32⟩ := centered c lp q ex
  have h4 : flag K 31 = 1 → flag K 47 = 1 → flag K 55 = 1 → flag K 4 = 1 := by
    simp only [flag_iff]
    exact fun i j k => (c4 i j k).2
  have h8 : flag K 31 = 1 → flag K 47 = 1 → flag K 59 = 1 → flag K 8 = 1 := by
    simp only [flag_iff]
    exact fun i j k => (c8 i j k).2
  have h16 : flag K 31 = 1 → flag K 55 = 1 → flag K 59 = 1 → flag K 16 = 1 := by
    simp only [flag_iff]
    exact fun i j k => (c16 i j k).2
  have h32 : flag K 47 = 1 → flag K 55 = 1 → flag K 59 = 1 → flag K 32 = 1 := by
    simp only [flag_iff]
    exact fun i j k => (c32 i j k).2
  unfold triads at *
  omega

theorem singleQ (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t])
    (fst : First F s (labels [p,p,a,b,d,t]))
    (ex : Exact F s (labels [p,p,a,b,d,t]) (labels [h]) H) :
    total (price (votes [p,p,a,b,d,t])) H ≤ 0 := by
  let K := box [p,p,a,b,d,t] H
  have c0 := (flag_iff K 0).mpr (presingle c q.terms fst ex)
  have no63 : flag K 63 = 0 :=
    (quadRanks c lp q (by simp : [h].Nodup) ex).2.2.2.2.2.2.2.2.2.2 (by simp)
  apply Int.le_trans (upperQ q ex)
  change QuadUpper K ≤ 0
  unfold QuadUpper
  by_cases p3 : 3 ∈ K
  · have f3 := (flag_iff K 3).mpr p3
    have h : edges K + 2*triads K ≤ extras K+4 := edge_budget c lp q ex
    unfold edges triads extras at h
    omega
  · have m : ∀ W, Active F s (labels [p,p,a,b,d,t]) W (labels [h]) → W p → False :=
      fun _ act wp => p3 ((tagQ_3 q ex).mpr (single_leaf c lp q.terms act wp))
    have m15 : flag K 15 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_15 q ex).mp h') (by simp [labels]))
    have m23 : flag K 23 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_23 q ex).mp h') (by simp [labels]))
    have m39 : flag K 39 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_39 q ex).mp h') (by simp [labels]))
    have m27 : flag K 27 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_27 q ex).mp h') (by simp [labels]))
    have m43 : flag K 43 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_43 q ex).mp h') (by simp [labels]))
    have m51 : flag K 51 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_51 q ex).mp h') (by simp [labels]))
    have m31 : flag K 31 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_31 q ex).mp h') (by simp [labels]))
    have m47 : flag K 47 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_47 q ex).mp h') (by simp [labels]))
    have m55 : flag K 55 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_55 q ex).mp h') (by simp [labels]))
    have m59 : flag K 59 = 0 :=
      ite_eq_right (fun h' => m _ ((tagQ_59 q ex).mp h') (by simp [labels]))
    omega

#print axioms orient
#print axioms singleQ
end
end H7Leaf
