import H7ThreeTight

/-! Two independent recoveries above the first nonempty core.
There is no rank or maximal-selection premise in this deduction. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {U : List (Region α)} {r : Nat}

theorem pure_strict_distinct (s : System F) (fm : F M) (all : ∀ x, x ∈ S)
    (k : core F M x) (prior : ∀ E, F E → Proper E M → ∀ z, ¬ core F E z) :
    ∃ z ∈ S, ∃ y ∈ S, z ≠ y ∧ ∃ E B H D, Recovery F M E H ∧ Recovery F M B D ∧
      M z ∧ ¬ E z ∧ M y ∧ ¬ B y ∧ E ≠ B ∧ H ≠ D := by
  have zm : Proper zero M :=
    ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ k.1)⟩
  obtain ⟨E,ce,_⟩ := cofinal s.cap fm s.bottom zm
  obtain ⟨z,mz,ez⟩ := outside ce.lt
  have xz : x ≠ z := fun e => ez (e ▸ k.2 E ce)
  have sing : Proper (labels [z]) M := by
    constructor
    · intro a ha
      have e : a = z := by simpa [labels] using ha
      exact e.symm ▸ mz
    · intro e
      have xx : labels [z] x := e.symm ▸ k.1
      exact xz (by simpa [labels] using xx)
  obtain ⟨B,cb,sub⟩ := cofinal s.cap fm (s.atoms z) sing
  have bz : B z := sub z (by simp [labels])
  obtain ⟨y,my,by'⟩ := outside cb.lt
  have zy : z ≠ y := fun e => by' (e ▸ bz)
  have eb : E ≠ B := fun e => ez (e.symm ▸ bz)
  have nr (V : Region α) (cv : Cover F V M) : Nonretained F V M :=
    fun t => prior V cv.low cv.lt x (t x k)
  obtain ⟨H,_,u⟩ := recovery_exists s.good ce (nr E ce)
  obtain ⟨D,_,v⟩ := recovery_exists s.good cb (nr B cb)
  have hd : H ≠ D := fun e => eb (u.unique (e.symm ▸ v))
  exact ⟨z,all z,y,all y,zy,E,B,H,D,u,v,mz,ez,my,by',eb,hd⟩

theorem pure_strict (s : System F) (fm : F M) (all : ∀ x, x ∈ S)
    (k : core F M x) (prior : ∀ E, F E → Proper E M → ∀ z, ¬ core F E z) :
    ∃ z ∈ S, ∃ y ∈ S, z ≠ y ∧ ∃ E B H D, Recovery F M E H ∧ Recovery F M B D ∧
      M z ∧ ¬ E z ∧ M y ∧ ¬ B y := by
  obtain ⟨z,sz,y,sy,zy,E,B,H,D,u,v,mz,ez,my,by',_,_⟩ :=
    pure_strict_distinct s fm all k prior
  exact ⟨z,sz,y,sy,zy,E,B,H,D,u,v,mz,ez,my,by'⟩

end
end H7Three
#check H7Three.pure_strict
#print axioms H7Three.pure_strict_distinct
#print axioms H7Three.pure_strict

