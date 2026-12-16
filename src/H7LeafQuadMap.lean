import H7LeafStrip
/-! P has weight two, realized by duplicating its bit in the score,
not by changing the actual rows. -/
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


variable (q : Quad F p [a,b,d,t])
include q

theorem tagQ_3 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    3 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_4 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    4 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [a]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_8 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    8 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_16 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    16 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_32 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    32 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_12 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    12 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [a,b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_20 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    20 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [a,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_36 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    36 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [a,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_24 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    24 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [b,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_40 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    40 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [b,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_48 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    48 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [d,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_15 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    15 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_23 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    23 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_39 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    39 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_27 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    27 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,b,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_43 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    43 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,b,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_51 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    51 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,d,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_31 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    31 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,b,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_47 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    47 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,b,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_55 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    55 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,d,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_59 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    59 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,b,d,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_63 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    63 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a,b,d,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_7 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    7 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,a]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_11 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    11 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,b]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_19 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    19 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,d]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem tagQ_35 (ex : Exact F s (labels [p,p,a,b,d,t]) U H) :
    35 ∈ box [p,p,a,b,d,t] H ↔ Active F s (labels [p,p,a,b,d,t]) (labels [p,t]) U := by
  have nd := q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

omit q
#print axioms tagQ_63
end
end H7Leaf
