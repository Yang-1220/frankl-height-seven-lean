import H7LeafRanks
/-! Exact encodings for the six-letter comparison. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}


variable (q : Defect F p a b d i j)
include q

theorem tag6_1 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    1 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_2 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    2 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [a]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_4 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    4 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_8 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    8 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_16 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    16 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_32 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    32 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_3 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    3 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_5 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    5 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_9 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    9 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_17 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    17 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_33 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    33 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_18 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    18 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [a,i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_34 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    34 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [a,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_15 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    15 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,b,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_23 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    23 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,b,i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_39 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    39 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,b,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_27 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    27 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,d,i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_43 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    43 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,d,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_51 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    51 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,i,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_29 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    29 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,b,d,i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_45 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    45 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,b,d,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_54 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    54 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [a,b,i,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_58 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    58 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [a,d,i,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_31 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    31 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,b,d,i]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_47 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    47 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,b,d,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_55 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    55 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,b,i,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tag6_59 (ex : Exact F s (labels [p,a,b,d,i,j]) U H) :
    59 ∈ box [p,a,b,d,i,j] H ↔ Active F s (labels [p,a,b,d,i,j]) (labels [p,a,d,i,j]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

omit q
#print axioms tag6_59
end
end H7Leaf
