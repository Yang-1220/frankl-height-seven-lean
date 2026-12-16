import H7MixedDouble

/-! A unified fresh-slot theorem for arbitrary generators of the minimum.
Its conclusion concerns Slot and Vacant only. It does not assert that the
flower automatically has depth exactly three, or that all other menus
are compatible with its requested row. -/
namespace H7Mixed
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel
open H7FourBase H7FourProduce H7TripleBridge H7PetalSlots Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {D U V M A T : Region α} {H L K : List (Region α)} {P : List (Token α)}
variable {G J : List α} {p a i j x y z b c : α}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {r : Rep α} {E : Served α}

/-- The R18 ticket argument uses only distinctness and the original
core relation once actual double layers have been constructed. Here it
is instantiated with Raw rather than the strict all-terminal Base. -/
theorem fresh_many (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (b : Raw F M p a i j)
    (fixed : Fixed F r) (menu : Menu F p a i j E) (nk : K.Nodup)
    (big : G.length ≤ K.length + 3) (rows : ∀ U ∈ K, Double F s p a i j U) :
    Vacant F r (pair F i j) E := by
  apply Classical.byContradiction
  intro full
  have ij : i ≠ j := fun h => (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp b.nd).2).2).1 (by simp [h])
  have c := counts f bot
  have pc := pair_cap f bot cap
  let Z := G.filter (fun t => decide (¬ pair F i j t ∧ t ≠ p))
  have nz : Z.Nodup := ng.sublist List.filter_sublist
  have dis : ([p,a,i,j] ++ Z).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨b.nd,nz,?_⟩
    intro x hx t mem eq
    subst t
    have z : ¬ pair F i j x ∧ x ≠ p := of_decide_eq_true (List.mem_filter.mp mem).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact z.2 rfl
    · exact z.1 b.core
    · exact z.1 (H7Exchange.left _ _ _)
    · exact z.1 (H7Exchange.right _ _ _)
  have bound := dis.length_le_of_subset (l₂:=G) (fun x _ => all x)
  have pay : ∀ U ∈ K, ∃ z ∈ Z, Ticket F E a i j U z := by
    intro U h
    obtain ⟨z,out,ne,t⟩ := ticket_if_full c.good pc (c.pair ij) ij (rows _ h) fixed menu full
    exact ⟨z,List.mem_filter.mpr ⟨all z,decide_eq_true ⟨out,ne⟩⟩,t⟩
  have enough := charge_between (Ticket F E a i j) K Z
    (fun _ _ _ m n => ticket_unique c.good pc b.core menu (rows _ m) (rows _ n)) nk pay
  simp only [List.length_append,List.length_cons,List.length_nil] at bound
  omega


theorem mixed_fresh (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G) (fixed : Fixed F r)
    (b : Raw F M p a i j) (menu : Menu F p a i j E) (ni : ¬ Terminal F i) :
    Vacant F r (pair F i j) E := by
  obtain ⟨x,y,l⟩ := lifts b f stars bot cap ni
  obtain ⟨⟨s,K,nk,big,rows⟩,_⟩ := doubles f stars bot cap ng all l
  exact fresh_many f bot cap ng all b fixed menu nk big rows

theorem flip_menu (menu : Menu F p a i j E) : Menu F p a j i E := by
  refine ⟨?_,menu.once,?_⟩
  · intro T A M h
    obtain ⟨q,np,eqA,eqM,d,ni,nj⟩ := menu.real _ _ _ h
    rw [flip_pair F j i]
    exact ⟨q,np,eqA,eqM,d,nj,ni⟩
  · rw [flip_pair F j i]
    exact menu.unpaid

theorem fresh (f : Family F L) (stars : Stars F) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ x, x ∈ G) (fixed : Fixed F r)
    (b : Raw F M p a i j) (menu : Menu F p a i j E) :
    Vacant F r (pair F i j) E := by
  by_cases ti : Terminal F i
  · by_cases tj : Terminal F j
    · have raw : Base F M p a i j :=
        ⟨⟨b.nd,b.tp,b.ta,ti,tj,b.unique⟩,b.target,b.depth,b.minimum,b.core⟩
      exact H7PureDispatch.fresh f stars bot cap ng all fixed p a i j M E raw menu
    · rw [flip_pair F i j]
      exact mixed_fresh f stars bot cap ng all fixed (b.flip (counts f bot).good)
        (flip_menu menu) tj
  · exact mixed_fresh f stars bot cap ng all fixed b menu ti

set_option pp.fullNames true
#print axioms fresh_many
#print axioms mixed_fresh
#print axioms fresh
#check fresh
end
end H7Mixed
