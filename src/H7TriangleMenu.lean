import H7TriangleSixGeometry

/-! Rank-three partner and triple tests inside a one-switch minimum. -/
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


theorem minimumMenu (ctx : World F L G)
    (act : Active F s S W (labels [h])) (wx : W x)
    (low : ∀ t, W t → t ≠ x → t∉I → Rank F [x,t] 3)
    (trip : ∀ y∈I, ∀ z∈I, y≠z → Rank F [x,y,z] 3) :
    Active F s S (labels [x]) (labels [h]) ∨ ∃ y∈I, Active F s S (labels [x,y]) (labels [h]) := by
  have act' := single_restrict ctx.toSystem act wx
  have menu : ∀ t, proj W (pair F x h) t → t ≠ x → t∈I := by
    intro t tt ne
    apply Classical.byContradiction
    intro no
    exact ctx.missing (low t tt.1 ne no) act (by simp [Incl,labels,wx,tt.1]) wx
      (by simp [Incl,labels,left F x h,tt.2])
  have ux : proj W (pair F x h) x := ⟨wx,left F x h⟩
  by_cases eq : proj W (pair F x h) = labels [x]
  · exact Or.inl (eq ▸ act')
  right
  obtain ⟨y,hy,ne⟩ : ∃ y, proj W (pair F x h) y ∧ y≠x := by
    apply Classical.byContradiction
    intro no
    apply eq
    refine incl_antisymm ?_ (incl_one.mpr ux)
    intro y hy
    have e : y=x := Classical.byContradiction (fun n => no ⟨y,hy,n⟩)
    simp [labels,e]
  have yi := menu y hy ne
  refine ⟨y,yi,?_⟩
  have eq' : proj W (pair F x h) = labels [x,y] := by
    apply incl_antisymm
    · intro z hz
      by_cases zx : z=x
      · simp [labels,zx]
      by_cases zy : z=y
      · simp [labels,zy]
      exact False.elim (ctx.missing (trip y yi z (menu z hz zx) (Ne.symm zy)) act
        (by simp [Incl,labels,wx,hy.1,hz.1]) wx
        (by simp [Incl,labels,left F x h,hy.2,hz.2]))
    · intro z m
      simp [labels] at m
      exact m.elim (fun r => r.symm ▸ ux) (fun r => r.symm ▸ hy)
  exact eq' ▸ act'

theorem minFlag2 {K : List Nat} {m n k l : Nat} (h : m∈K → n∈K ∨ k∈K ∨ l∈K) :
    flag K m ≤ flag K n + flag K k + flag K l := by
  have := flag_small K m
  simp only [←flag_iff] at h
  omega

theorem minFlag3 {K : List Nat} {m n k l w : Nat}
    (h : m∈K → n∈K ∨ k∈K ∨ l∈K ∨ w∈K) :
    flag K m ≤ flag K n + flag K k + flag K l + flag K w := by
  have := flag_small K m
  simp only [←flag_iff] at h
  omega

theorem menu2 (ctx : World F L G)
    (act : Active F s S W (labels [h])) (wx : W x)
    (sub : Incl W (labels [x,p,y,z])) (pr : Rank F [x,p] 3)
    (tr : Rank F [x,y,z] 3) :
    Active F s S (labels [x]) (labels [h]) ∨
    Active F s S (labels [x,y]) (labels [h]) ∨ Active F s S (labels [x,z]) (labels [h]) := by
  have low : ∀ t, W t → t ≠ x → t∉[y,z] → Rank F [x,t] 3 := by
    intro t wt ne no
    have m := sub t wt
    have eq : t=p := by simp [labels] at m no; grind
    exact eq.symm ▸ pr
  have tri : ∀ u∈[y,z], ∀ v∈[y,z], u≠v → Rank F [x,u,v] 3 := by
    intro u hu v hv ne
    exact tr.mono (by simp [Incl,labels] at hu hv ⊢; grind)
  rcases minimumMenu ctx act wx low tri with m|⟨v,hv,m⟩
  · exact Or.inl m
  simp at hv
  exact Or.inr (hv.elim (fun e => Or.inl (e ▸ m)) (fun e => Or.inr (e ▸ m)))

theorem menu3 (ctx : World F L G)
    (act : Active F s S W (labels [h])) (wx : W x)
    (sub : Incl W (labels [x,p,y,z,w])) (pr : Rank F [x,p] 3)
    (tr : Rank F [x,y,z] 3) (tr' : Rank F [x,y,w] 3) (tr'' : Rank F [x,z,w] 3) :
    Active F s S (labels [x]) (labels [h]) ∨
    Active F s S (labels [x,y]) (labels [h]) ∨
    Active F s S (labels [x,z]) (labels [h]) ∨ Active F s S (labels [x,w]) (labels [h]) := by
  have low : ∀ t, W t → t ≠ x → t∉[y,z,w] → Rank F [x,t] 3 := by
    intro t wt ne no
    have m := sub t wt
    have eq : t=p := by simp [labels] at m no; grind
    exact eq.symm ▸ pr
  have tri : ∀ u∈[y,z,w], ∀ v∈[y,z,w], u≠v → Rank F [x,u,v] 3 := by
    intro u hu v hv ne
    by_cases hy : u=y ∨ v=y
    · by_cases hz : u=z ∨ v=z
      · exact tr.mono (by simp [Incl,labels] at hu hv ⊢; grind)
      · exact tr'.mono (by simp [Incl,labels] at hu hv ⊢; grind)
    · exact tr''.mono (by simp [Incl,labels] at hu hv ⊢; grind)
  rcases minimumMenu ctx act wx low tri with m|⟨v,hv,m⟩
  · exact Or.inl m
  simp at hv
  rcases hv with e|e|e
  · exact Or.inr (Or.inl (e ▸ m))
  · exact Or.inr (Or.inr (Or.inl (e ▸ m)))
  · exact Or.inr (Or.inr (Or.inr (e ▸ m)))

#print axioms menu2
#print axioms menu3
end
end H7Triangle
