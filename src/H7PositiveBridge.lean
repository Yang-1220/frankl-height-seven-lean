import H7PetalSlots
import H7FourShapes

/-! Connect the credit-producing four-letter comparison with the
seven-letter contradiction and the genuine fresh-slot injection. -/
namespace H7PositiveBridge
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel
open H7TripleBridge H7PetalFinal H7PetalSlots H7FourBase H7FourProduce Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {Q : Quad α}
variable {M R U : Region α} {L K : List (Region α)} {G : List α}
variable {p a i j : α} {r : Rep α} {E : Served α}

def arrange (b : Base F M p a i j) : Quad α :=
  ⟨p,i,a,j,(List.Perm.cons p (List.Perm.swap a i [j])).nodup_iff.mpr b.nd⟩

theorem terms (b : Base F M p a i j) : ∀ x, S (arrange b) x → Terminal F x := by
  intro x hx
  change x ∈ [p,i,a,j] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b.tp
  · exact b.ti
  · exact b.ta
  · exact b.tj

theorem positive_double (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (b : Base F M p a i j) (first : First F s (S (arrange b)))
    (h : Positive F s (arrange b) U) : Double F s p a i j U := by
  have eq1 : S (arrange b) = labels [p,a,i,j] := funext (fun _ =>
    propext (List.Perm.cons p (List.Perm.swap a i [j])).mem_iff)
  have eq2 : flower (arrange b) = labels [a,i,j] := funext (fun _ =>
    propext (List.Perm.swap a i [j]).mem_iff)
  obtain ⟨live,nop,core,side,casesU⟩ := h
  rw [eq1] at first live
  rw [eq2] at live
  rcases casesU with ⟨x,y,ne,eq,dep,sep⟩|⟨x,y,z,nd,eq⟩
  · exact ⟨live,nop,core,side,sep,dep,x,y,ne,congrArg (cl F) eq⟩
  · subst U
    exact False.elim (no_triple f stars bot cap ng all b
      (s:=s) (J:=[x,y,z]) ⟨first,nd,rfl,live,core,side⟩)

theorem fresh_of_positive (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (b : Base F M p a i j) (fixed : Fixed F r) (menu : Menu F p a i j E)
    (large : ∃ (s : Schedule α) (K : List (Region α)), First F s (S (arrange b)) ∧
      K.Nodup ∧ G.length ≤ K.length + 3 ∧ ∀ U ∈ K, Positive F s (arrange b) U) :
    Vacant F r (pair F i j) E := by
  obtain ⟨s,K,first,nd,big,rows⟩ := large
  exact fresh_of_many f bot cap ng all b fixed menu nd big
    (fun U m => positive_double f stars bot cap ng all b first (rows U m))

#print axioms positive_double
#print axioms fresh_of_positive
end
end H7PositiveBridge
