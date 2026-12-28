import H7TriangleBase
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

theorem t4_1 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    1 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_2 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    2 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [b]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_3 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    3 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,b]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_4 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    4 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_5 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    5 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_6 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    6 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [b,c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_7 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    7 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,b,c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_8 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    8 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_9 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    9 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_10 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    10 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [b,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_11 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    11 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,b,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_12 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    12 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [c,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_13 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    13 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,c,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_14 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    14 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [b,c,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t4_15 (_nd : [a,b,c,d].Nodup) (ex : Exact F s (labels [a,b,c,d]) U H) :
    15 ∈ box [a,b,c,d] H ↔ Active F s (labels [a,b,c,d]) (labels [a,b,c,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

#print axioms t4_15
end
end H7Triangle
