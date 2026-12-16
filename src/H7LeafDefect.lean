import H7LeafFour
/-! The four-letter comparison extracts a genuine two-switch defect.
The switches inevitably are isolates, not merely terminal replacements. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}


theorem permed (pr : I.Perm J) : labels I = labels J :=
  funext fun _ => propext pr.mem_iff

theorem vperm (pr : I.Perm J) : price (votes I) = price (votes J) := by
  funext W
  induction pr with
  | nil => rfl
  | cons _ _ ih => simp [price,votes] at *; exact ih
  | swap => simp [price,votes]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem Tri.permute (q : Tri F p a b d) (pr : [a,b,d].Perm [x,y,z]) :
    Tri F p x y z := by
  have pall := pr.cons p
  have back : ∀ t ∈ [x,y,z], t ∈ [a,b,d] := fun _ m => pr.mem_iff.mpr m
  refine ⟨pall.nodup_iff.mp q.nd,fun t m => q.terms t (pall.mem_iff.mpr m),
    ⟨pr.nodup_iff.mp q.fr.1.nd,?_,q.fr.1.off.weaken back⟩,?_⟩
  · obtain ⟨T,ft,tp,on⟩ := q.fr.1.on
    exact ⟨T,ft,tp,fun t m => on t (back t m)⟩
  · rw [←permed pr]; exact q.fr.2

/-- Only original labels appear. The two active traces share a schedule
and the same actual pair of exterior labels. -/
structure Defect (F : Region α → Prop) (p a b d i j : α) : Prop where
  q : Tri F p a b d
  nd : [p,a,b,d,i,j].Nodup
  terms : ∀ x ∈ [p,a,b,d,i,j], Terminal F x
  nleaf : ¬ Leaf F a ∧ ¬ Leaf F i ∧ ¬ Leaf F j
  hit : pair F i j a
  alive : ∃ s, Active F s (labels [p,a,b,d]) (labels [p,a,b]) (labels [i,j]) ∧
    Active F s (labels [p,a,b,d]) (labels [p,a,d]) (labels [i,j])

theorem defect_at (c : System F L G) (lp : Leaf F p) (q : Tri F p a b d)
    (fst : First F s (labels [p,a,b,d]))
    (nd : [i,j].Nodup) (ex : Exact F s (labels [p,a,b,d]) (labels [i,j]) H)
    (pos : 0 < total (price (votes [p,a,b,d])) H)
    (na : ¬ Leaf F a) (hit : pair F i j a)
    (ma : Active F s (labels [p,a,b,d]) (labels [a]) (labels [i,j])) :
    Defect F p a b d i j := by
  have n := q.nd
  have ne : i ≠ j := by simpa using nd
  have bad13 : flag (box [p,a,b,d] H) 13 ≠ 1 := by
    intro f
    have h := double_forces ((tag4_13 q ex).mp ((flag_iff _ _).mp f)) (by simp [labels]) hit
    simp [labels] at h n
    grind
  have min2 := (flag_iff _ 2).mpr ((tag4_2 q ex).mpr ma)
  have pos' := Int.lt_of_lt_of_le pos (upper4 q ex)
  have bad15 := (fourRanks c lp q nd ex).2.2.2
  simp only [List.length_cons,List.length_nil] at bad15
  have f7 := flag_small (box [p,a,b,d] H) 7
  have f11 := flag_small (box [p,a,b,d] H) 11
  have f13 := flag_small (box [p,a,b,d] H) 13
  have f15 := flag_small (box [p,a,b,d] H) 15
  unfold FourUpper at pos'
  have ab := (tag4_7 q ex).mp ((flag_iff _ _).mp (by omega))
  have ad := (tag4_11 q ex).mp ((flag_iff _ _).mp (by omega))
  have ta := q.terms a (by simp)
  obtain ⟨ti,ni⟩ := isolate_first c lp ta na ab (by simp [labels]) (by simp [labels]) ne hit
  have eq := permed (List.Perm.swap j i [])
  have ab' := ab
  rw [eq] at ab'
  have hit' : pair F j i a := by unfold pair; rw [←eq]; exact hit
  obtain ⟨tj,nj⟩ := isolate_first c lp ta na ab' (by simp [labels]) (by simp [labels]) ne.symm hit'
  have oi := exterior fst ma (x:=i) (by simp [labels])
  have oj := exterior fst ma (x:=j) (by simp [labels])
  refine ⟨q,?_,?_,⟨na,ni,nj⟩,hit,s,ab,ad⟩
  · simp [labels] at oi oj n ⊢
    grind
  · intro x mx
    have terms := q.terms
    simp at mx terms
    grind

theorem defective_pair (c : System F L G) (lp : Leaf F p) (q : Tri F p a b d)
    (fst : First F s (labels [p,a,b,d]))
    (nd : [i,j].Nodup) (ex : Exact F s (labels [p,a,b,d]) (labels [i,j]) H)
    (pos : 0 < total (price (votes [p,a,b,d])) H)
    (no : ¬ Active F s (labels [p,a,b,d]) zero (labels [i,j])) :
    ∃ x y z, Defect F p x y z i j := by
  obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr ex.2.1)
  obtain ⟨x,xs,nx,hit,ac⟩ :=
    (min_pair_cases c (by simpa using nd : i ≠ j) q.terms ((ex.2.2 _).mp m)).resolve_left no
  have aux : ∀ y z, [a,b,d].Perm [x,y,z] → Defect F p x y z i j := by
    intro y z pr
    have pall := pr.cons p
    change Active F s (labels [p,a,b,d]) (labels [x]) (labels [i,j]) at ac
    rw [permed pall] at fst ex ac
    rw [vperm pall] at pos
    exact defect_at c lp (q.permute pr) fst nd ex pos nx hit ac
  refine ⟨x,?_⟩
  simp at xs
  rcases xs with e|e|e|e
  · exact False.elim (nx (e.symm ▸ lp))
  · subst x; exact ⟨b,d,aux _ _ (List.Perm.refl _)⟩
  · subst x; exact ⟨a,d,aux _ _ (List.Perm.swap b a [d])⟩
  · subst x
    exact ⟨a,b,aux _ _ (((List.Perm.swap d b []).cons a).trans (List.Perm.swap d a [b]))⟩

/-- Given any forcing triple of labels (even nonterminals), a six-terminal
configuration with both required degree-two traces exists. -/
theorem forced_defect (c : System F L G) (lp : Leaf F p) (f : Forced F p I)
    (len : I.length = 3) : ∃ a b d i j, Defect F p a b d i j := by
  obtain ⟨a,b,d,q⟩ := tri_exists c lp f len
  obtain ⟨s,J,H,fst,nd,ex,pos⟩ :=
    testPositive c (labels [p,a,b,d]) (votes [p,a,b,d]) (all_votes _)
      (fun _ _ _ ex => zero4 c q ex)
  obtain ⟨l,no⟩ := double4 c lp q fst nd ex pos
  match J with
  | [i,j] =>
    obtain ⟨x,y,z,D⟩ := defective_pair c lp q fst nd ex pos no
    exact ⟨x,y,z,i,j,D⟩
  | [] | [_] | _::_::_::_ => simp at l

#print axioms forced_defect
end
end H7Leaf
