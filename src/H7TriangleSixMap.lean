import H7TriangleRidge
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

theorem t6_1 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    1 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_2 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    2 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_3 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    3 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_4 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    4 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_5 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    5 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_6 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    6 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b,c]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_8 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    8 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_9 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    9 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_10 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    10 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_12 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    12 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [c,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_16 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    16 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_17 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    17 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_18 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    18 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_20 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    20 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [c,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_24 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    24 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [d,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_32 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    32 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_33 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    33 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_34 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    34 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_36 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    36 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [c,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_40 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    40 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [d,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_48 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    48 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_29 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    29 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,c,d,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_45 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    45 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,c,d,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_30 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    30 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b,c,d,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_46 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    46 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [b,c,d,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_51 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    51 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_53 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    53 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,c,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_57 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    57 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,d,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_23 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    23 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_27 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    27 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,d,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_39 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    39 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_43 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    43 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,d,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_55 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    55 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_59 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    59 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,d,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_61 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    61 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,c,d,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_15 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    15 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,d]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_31 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    31 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,d,i]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_47 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    47 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,d,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

theorem t6_63 (_nd : [a,b,c,d,i,j].Nodup) (ex : Exact F s (labels [a,b,c,d,i,j]) U H) :
    63 ∈ box [a,b,c,d,i,j] H ↔ Active F s (labels [a,b,c,d,i,j]) (labels [a,b,c,d,i,j]) U := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at _nd
  apply in_bit ex
  · simp only [encode,bit,labels,List.mem_cons,List.not_mem_nil]
    grind
  · simp [Incl,labels] <;> grind

#print axioms t6_63
end
end H7Triangle
