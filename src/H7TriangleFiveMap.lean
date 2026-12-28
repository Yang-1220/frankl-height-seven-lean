import H7TriangleFiveData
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


theorem t5_1 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    1 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_2 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    2 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [b]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_4 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    4 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_8 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    8 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_16 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    16 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_7 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    7 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_11 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    11 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_13 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    13 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,c,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_14 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    14 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [b,c,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_19 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    19 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_21 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    21 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,c,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_22 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    22 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [b,c,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_25 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    25 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_26 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    26 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [b,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_28 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    28 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [c,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_15 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    15 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,c,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_23 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    23 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,c,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_27 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    27 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_29 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    29 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,c,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_30 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    30 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [b,c,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t5_31 (_nd : [a,b,c,i,j].Nodup) (ex : Exact F s (labels [a,b,c,i,j]) U H) :
    31 ∈ box [a,b,c,i,j] H ↔ Active F s (labels [a,b,c,i,j]) (labels [a,b,c,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

#print axioms t5_1
#print axioms t5_31
end
end H7Triangle

