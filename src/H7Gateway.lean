import H7ReducedRows

/-! Original arbitrary-ambient predicate family → a finite reduced
omission model, with star structure, unique predecessor, proper rows,
one-column witnesses, and pair depth at most three all proved.
No assumption of existence of a reduced model is made. -/
namespace H7Gateway
open H7Profile H7WeakGround FranklGenerators H7Exchange H7RankCap
open H7OrderedMargins H7DeepSlice H7Forced H7ResidualGreedy H7ReducedRows Classical
noncomputable section

universe u
variable {α : Type u}

/-- The input hypothesis in the original language; strict steps count
among nonempty members, with no artificial endpoint. -/
theorem valid_predicates (A : List (Region α)) (hne : A ≠ []) (hd : A.Nodup)
    (nonempty : ∀ D ∈ A, ∃ x, D x)
    (unions : ∀ D ∈ A, ∀ E ∈ A, (fun x => D x ∨ E x) ∈ A)
    (height : NoEight (fun D => D ∈ A)) :
    valid (fun x D => D x) A := by
  refine ⟨hne,hd,nonempty,?_,?_,?_⟩
  · intro a _ b _ h
    exact funext fun x => propext (h x)
  · intro a ha b hb
    exact ⟨_,unions a ha b hb,fun _ => Iff.rfl⟩
  · have hs : ∀ a b : Region α, strict (fun x d => d x) a b → Proper a b := by
      intro a b h
      refine ⟨h.1,?_⟩
      intro e
      subst b
      exact h.2 (fun _ hx => hx)
    intro a ha b hb c hc d hd' e he f hf g hg z hz h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact height a b c d e f g z ha hb hc hd' he hf hg hz
      (hs a b h₁) (hs b c h₂) (hs c d h₃) (hs d e h₄)
      (hs e f h₅) (hs f g h₆) (hs g z h₇)

structure Reduced (F : Region α → Prop) (L : List (Region α)) (G : List α) : Prop where
  family : Family F L
  stars : Stars F
  bottom : F zero
  unique : Unique F
  cap : Cap F 6
  nd : G.Nodup
  all : ∀ x, x ∈ G
  proper : ProperRows F
  collision : Collision F
  pc : PairCap F 3

theorem reduced_of_minimal {T : Rows} {U : Row} (m : Minimal T U) :
    ∃ G, Reduced (system T) (omitted T) G := by
  obtain ⟨G,ng,all⟩ := exhaustive m.2.1
  have f := family m
  have bot := bottom m.1.1
  have c := cap m.1.1
  have p := proper m.1.1
  have coll := collision m
  exact ⟨G,f,H7Forced.stars f bot c p coll,bot,
    H7Forced.unique_predecessor f bot c p coll,c,ng,all,p,coll,rank_three m⟩

/-- A genuine counterexample to strict majority on any ambient type
would give a reduced finite family on a small type. -/
theorem counterexample (A : List (Region α)) (hne : A ≠ []) (hd : A.Nodup)
    (nonempty : ∀ D ∈ A, ∃ x, D x)
    (unions : ∀ D ∈ A, ∀ E ∈ A, (fun x => D x ∨ E x) ∈ A)
    (height : NoEight (fun D => D ∈ A))
    (weak : ∀ x, 2 * occ (fun y D => D y) A x ≤ A.length) :
    ∃ (β : Type) (F : Region β → Prop) (L : List (Region β)) (G : List β),
      Reduced F L G := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx⟩ := reduce_to_minimal (fun y D => D y) A
    (valid_predicates A hne hd nonempty unions height) (by
      intro T U m
      obtain ⟨G,g⟩ := reduced_of_minimal m
      exact bad ⟨Point T,system T,omitted T,G,g⟩)
  exact Nat.not_lt_of_ge (weak x) hx

/-- Conditional only: the remaining input is the rank-≤3 contradiction. -/
theorem strict_of_reduced
    (step : ∀ {β : Type} {F : Region β → Prop} {L G}, Reduced F L G → False)
    (A : List (Region α)) (hne : A ≠ []) (hd : A.Nodup)
    (nonempty : ∀ D ∈ A, ∃ x, D x)
    (unions : ∀ D ∈ A, ∀ E ∈ A, (fun x => D x ∨ E x) ∈ A)
    (height : NoEight (fun D => D ∈ A)) :
    ∃ x, A.length < 2 * occ (fun y D => D y) A x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,_,r⟩ := counterexample A hne hd nonempty unions height
    (fun x => Nat.le_of_not_gt (fun hx => hn ⟨x,hx⟩))
  exact step r

end
end H7Gateway
#check H7Gateway.counterexample
#print axioms H7Gateway.counterexample
#print axioms H7Gateway.strict_of_reduced

