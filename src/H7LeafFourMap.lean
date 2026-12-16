import H7LeafGeometry
/-! Four-terminal test: exact translation between supports and bit tags. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}

theorem in_box (ex : Exact F s (labels I) U H) (sub : Incl W (labels I)) :
    encode I W ∈ box I H ↔ Active F s (labels I) W U := by
  constructor
  · intro m
    obtain ⟨V,hv,e⟩ := List.mem_map.mp m
    have act := (ex.2.2 _).mp hv
    have same := (encode_agree I).mp e
    have eq := incl_antisymm (fun x h => (same x (subset_retained act x h)).mp h)
      (fun x h => (same x (sub x h)).mpr h)
    exact eq ▸ act
  · exact fun a => List.mem_map.mpr ⟨W,(ex.2.2 W).mpr a,rfl⟩

theorem in_zero (ex : Exact F s (labels I) U H) :
    0 ∈ box I H ↔ Active F s (labels I) zero U := by
  have e := in_box ex (show Incl zero (labels I) from fun _ h => False.elim h)
  rwa [zeroCode] at e

theorem in_bit (ex : Exact F s (labels I) U H)
    {n : Nat} (e : encode I W = n) (sub : Incl W (labels I)) :
    n ∈ box I H ↔ Active F s (labels I) W U := by
  rw [←e]
  exact in_box ex sub

theorem vote_local (ex : Exact F s (labels I) U H)
    (pay costs : List Nat) (nc : costs.Nodup)
    (pos : ∀ W∈H, 0 < price (votes I) W → encode I W ∈ pay) :
    total (price (votes I)) H ≤ (acc (avail (plus I.length) (box I H)) pay : Int)
      - acc (avail (minus I.length) (box I H)) costs :=
  local_score ex (vote_score I) pay costs nc pos

theorem eq_zero_iff (c : System F L G) (ex : Exact F s (labels I) zero H) :
    0 ∈ box I H := by
  apply (in_zero ex).mpr
  exact empty_index.mpr ⟨zero,c.bot,
    incl_antisymm (fun _ h => h.2) (fun _ h => False.elim h)⟩

theorem presingle (c : System F L G) (terms : ∀ x∈I, Terminal F x)
    (fst : First F s (labels I)) (ex : Exact F s (labels I) (labels [h]) H) :
    0 ∈ box I H := by
  obtain ⟨W,m⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr ex.2.1)
  have out := exterior fst ((ex.2.2 _).mp m) (x:=h) (by simp [labels])
  exact (in_zero ex).mpr (terminal_single fst c.bot (c.family.singles h) terms out c.stars)

theorem leaf_single (c : System F L G) (lp : Leaf F p) (terms : ∀ x∈I, Terminal F x)
    (ex : Exact F s (labels I) (labels [h]) H)
    (m : encode I W∈box I H) (sub : Incl W (labels I)) (wp : W p) :
    encode I (labels [p])∈box I H :=
  (in_box ex (incl_one.mpr (sub p wp))).mpr (single_leaf c lp terms ((in_box ex sub).mp m) wp)

structure Tri (F : Region α → Prop) (p a b d : α) : Prop where
  nd : [p,a,b,d].Nodup
  terms : ∀ x∈[p,a,b,d], Terminal F x
  fr : Forced F p [a,b,d]

theorem tri_exists (c : System F L G) (lp : Leaf F p) (f : Forced F p I)
    (len : I.length = 3) : ∃ a b d, Tri F p a b d := by
  obtain ⟨T,n,tg,g⟩ := terminalize c lp f
  have out : p ∉ T := fun m => g.1.off.out m (single_self F p)
  have n' : T.length = 3 := n.trans len
  match T with
  | [a,b,d] =>
    refine ⟨a,b,d,List.nodup_cons.mpr ⟨out,g.1.nd⟩,?_,g⟩
    intro z m
    rcases List.mem_cons.mp m with e|e
    · exact e.symm ▸ term c lp
    · exact tg z e
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n'

variable (q : Tri F p a b d)
include q
theorem tag4_1 (ex : Exact F s (labels [p,a,b,d]) U H) :
    1 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_2 (ex : Exact F s (labels [p,a,b,d]) U H) :
    2 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [a]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_4 (ex : Exact F s (labels [p,a,b,d]) U H) :
    4 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_8 (ex : Exact F s (labels [p,a,b,d]) U H) :
    8 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_3 (ex : Exact F s (labels [p,a,b,d]) U H) :
    3 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,a]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_5 (ex : Exact F s (labels [p,a,b,d]) U H) :
    5 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_9 (ex : Exact F s (labels [p,a,b,d]) U H) :
    9 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_7 (ex : Exact F s (labels [p,a,b,d]) U H) :
    7 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,a,b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_11 (ex : Exact F s (labels [p,a,b,d]) U H) :
    11 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,a,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_13 (ex : Exact F s (labels [p,a,b,d]) U H) :
    13 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,b,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag4_15 (ex : Exact F s (labels [p,a,b,d]) U H) :
    15 ∈ box [p,a,b,d] H ↔ Active F s (labels [p,a,b,d]) (labels [p,a,b,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind
omit q

#print axioms tri_exists
end
end H7Leaf
