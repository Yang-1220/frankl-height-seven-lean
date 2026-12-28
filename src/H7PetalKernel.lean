import H7MaskNormalize

/-! Reduction of failed PetalEscape to four terminals with three heavy
pair closures. No seven-letter active-index hypothesis is used here. -/
namespace H7PetalKernel
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer H7MaskSingle H7MaskNormalize Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {B : Alphabet α}
variable {M A X Y R D : Region α} {L : List (Region α)} {p a i j h t : α}

theorem counts (f : Family F L) (bot : F zero) : Counts F L := by
  refine ⟨f.exactRows,f.nd,bot,f.meets,?_⟩
  intro i j _
  have ci := complement_count L i
  have cj := complement_count L j
  have wi := f.weak i
  have wj := f.weak j
  have zeroSum := pair_identity L i j
  omega

theorem terminal_above (stars : Stars F) (h : α) : ∃ t, Terminal F t ∧ sing F t h := by
  by_cases q : Terminal F h
  · exact ⟨h,q,single_self F h⟩
  · apply Classical.byContradiction
    intro n
    apply q
    intro t th
    exact Classical.byContradiction (fun ne => n ⟨t,stars _ _ th ne,th⟩)

theorem flip_pair (F : Region α → Prop) (x y : α) :
    pair F x y = pair F y x := by
  have e : labels [x,y] = labels [y,x] := by
    funext z
    simp [labels,or_comm]
  exact congrArg (cl F) e

theorem flip_minimum (closed : ClosedWhenGood F) (fa : F A) (fm : F M)
    (m : Minimum F A M [i,j]) : Minimum F A M [j,i] := by
  have e : withLabels A [i,j] = withLabels A [j,i] := by
    funext z
    simp only [withLabels,List.mem_cons,List.not_mem_nil,or_false]
    rw [show (z=i ∨ z=j) = (z=j ∨ z=i) from propext or_comm]
  have low := (grow_le_iff F fm A [i,j]).mp (show Incl (grow F A [i,j]) M by
    rw [m.1]; exact incl_refl _)
  have x := grow_eq_cl F closed fa fm [i,j] low
  rw [e] at x low
  exact ⟨(grow_eq_cl F closed fa fm [j,i] low).trans (x.symm.trans m.1),m.2⟩

theorem petal_depth (f : Family F L) (bot : F zero)
    (ta : Terminal F a) (ne : a ≠ i) :
    Depth F (pair F a i) 2 := by
  have closed := (counts f bot).pair ne
  have h := single_self F i
  have d : Depth F (sing F i) 1 :=
    Depth.next (Depth.base bot) (f.singles i) ⟨fun _ z => False.elim z,by
      intro e; rw [← e] at h; exact h⟩
  apply Depth.next d closed
  refine ⟨force closed (H7Exchange.right F a i),?_⟩
  intro e
  exact ne (ta _ (e.symm ▸ H7Exchange.left F a i))

theorem flower_depth (f : Family F L) (bot : F zero) (ta : Terminal F a)
    (ne : a ≠ i) (ij : i ≠ j) (a0 : pair F i j a)
    (fx : F X) (xa : X a) (xi : X i) (xj : ¬ X j) :
    Depth F (pair F i j) 3 := by
  have fr := (counts f bot).pair ij
  have small := petal_depth f bot ta ne
  refine Depth.next small fr ⟨pair_le fr a0 (H7Exchange.left _ _ _),?_⟩
  intro e
  exact xj (pair_le fx xa xi _ (e.symm ▸ H7Exchange.right _ _ _))

structure Forbidden (F : Region α → Prop) (p i j t : α) : Prop where
  nd : [p,i,j,t].Nodup
  terms : ∀ x, labels [p,i,j,t] x → Terminal F x
  pij : ∀ D, F D → D p → D i → D j → Depth F D 6
  pjt : ∀ D, F D → D p → D j → D t → Depth F D 5
  pit : ∀ D, F D → D p → D i → D t → D j
  ij : Depth F (pair F i j) 3
  it : Depth F (pair F i t) 4
  jt : Depth F (pair F j t) 3

theorem excludes_to_four (f : Family F L) (bot : F zero) (stars : Stars F)
    (cap : Cap F 6) (fm : F M)
    (d : Depth F (pair F p a) 4)
    (m : Minimum F (pair F p a) M [i,j]) (core : pair F i j a)
    (tp : Terminal F p) (ta : Terminal F a) (ti : Terminal F i) (tj : Terminal F j)
    (pi' : p ≠ i) (pj : p ≠ j) (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j)
    (outside : ¬ pair F i j h) (take : Incl (pair F i j) (pair F i h))
    (bad : pair F j h a) : ∃ t, Forbidden F p i j t := by
  have c := counts f bot
  have q := faces c.good f.meets cap d fm m
  have ap := H7Exchange.left F p a
  have aa := H7Exchange.right F p a
  have fr := c.pair ij
  have fx := depth_closed F q.dx
  have r3 := flower_depth f bot ta ai ij core fx (q.ax.1 _ aa) q.xx q.xy
  have ih : i ≠ h := fun eq => outside (eq ▸ H7Exchange.left F i j)
  have fh := c.pair ih
  have d4 : Depth F (pair F i h) 4 := Depth.next r3 fh
    ⟨take,fun e => outside (e.symm ▸ H7Exchange.right F i h)⟩
  obtain ⟨t,tt,th⟩ := terminal_above stars h
  have out : ¬ pair F i j t := fun v => outside (force fr v _ th)
  have pt : p ≠ t := by
    intro e
    have xt := (show step F (pair F p a) i t from e ▸ q.ax.1 _ ap)
    have xh := force fx xt _ th
    exact q.xy (pair_le fx q.xx xh _ (take _ (H7Exchange.right _ _ _)))
  have it : i ≠ t := fun eq => out (eq ▸ H7Exchange.left F i j)
  have jt : j ≠ t := fun eq => out (eq ▸ H7Exchange.right F i j)
  have fit := c.pair it
  have fjt := c.pair jt
  have h1 := force fit (H7Exchange.right F i t) _ th
  have h2 := force fjt (H7Exchange.right F j t) _ th
  have lift : Incl (pair F i h) (pair F i t) :=
    pair_le fit (H7Exchange.left _ _ _) h1
  have same := saturation (pair_cap f bot cap) d4 it fit lift
  have it4 : Depth F (pair F i t) 4 := same ▸ d4
  have jta := pair_le fjt (H7Exchange.left F j t) h2 _ bad
  have jt3 : Depth F (pair F j t) 3 := Depth.next (petal_depth f bot ta aj) fjt
    ⟨pair_le fjt jta (H7Exchange.left _ _ _),by
      intro e
      have sub := pair_le fr core (H7Exchange.right F i j)
      exact out (sub _ (e.symm ▸ H7Exchange.right F j t))⟩
  have inclM (D : Region α) (fd : F D) (dp : D p) (di : D i) (dj : D j) : Incl M D := by
    have da := pair_le fd di dj _ core
    have incl := pair_le fd dp da
    rw [← m.1]
    apply (grow_le_iff F fd _ _).mpr
    intro z hz
    rcases hz with v|v
    · exact incl _ v
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at v
      rcases v with rfl|rfl
      · exact di
      · exact dj
  have d6 := Depth.next q.dx fm q.xm
  have eqM (D : Region α) (fd : F D) (dp : D p) (di : D i) (dj : D j) : M = D :=
    Classical.byContradiction (fun ne =>
      Nat.not_succ_le_self 6 (cap _ _ (Depth.next d6 fd ⟨inclM _ fd dp di dj,ne⟩)))
  refine ⟨t,⟨by simp [pi',pj,pt,ij,it,jt],?_,?_,?_,?_,r3,it4,jt3⟩⟩
  · intro x hx
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact tp
    · exact ti
    · exact tj
    · exact tt
  · intro D fd dp di dj
    exact eqM _ fd dp di dj ▸ d6
  · intro D fd dp dj dt
    have da := pair_le fd dj dt _ jta
    have side := step_le fd (pair_le fd dp da) dj
    by_cases e : step F (pair F p a) j = D
    · exact e ▸ q.dy
    · exact shorten (Depth.next q.dy fd ⟨side,e⟩) (by decide)
  · intro D fd dp di dt
    exact pair_le fd di dt _ (lift _ (take _ (H7Exchange.right F i j)))

theorem petal_or_obstruction (f : Family F L) (bot : F zero) (stars : Stars F)
    (cap : Cap F 6) (fm : F M) (d : Depth F (pair F B.p B.a) 4)
    (m : Minimum F (pair F B.p B.a) M [B.x,B.y]) (core : pair F B.x B.y B.a)
    (roots : Roots F B) :
    PetalEscape F B ∨ ∃ i j t, Forbidden F B.p i j t := by
  obtain ⟨tp,ta,tx,ty,_⟩ := roots
  have nd := B.nd
  simp only [List.nodup_cons] at nd
  have px : B.p ≠ B.x := fun e => nd.1 (by simp [e])
  have py : B.p ≠ B.y := fun e => nd.1 (by simp [e])
  have ax : B.a ≠ B.x := fun e => nd.2.1 (by simp [e])
  have ay : B.a ≠ B.y := fun e => nd.2.1 (by simp [e])
  have xy : B.x ≠ B.y := fun e => nd.2.2.1 (by simp [e])
  by_cases bad : ∃ i j t, Forbidden F B.p i j t
  · exact Or.inr bad
  left
  intro i j perm h out incl extra
  rcases perm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨t,q⟩ := excludes_to_four f bot stars cap fm d m core
      tp ta tx ty px py ax ay xy out incl extra
    exact bad ⟨_,_,_,q⟩
  · have rev := flip_minimum (counts f bot).good (depth_closed F d) fm m
    rw [flip_pair F B.x B.y] at core out incl
    obtain ⟨t,q⟩ := excludes_to_four f bot stars cap fm d rev core
      tp ta ty tx py px ay ax (Ne.symm xy) out incl extra
    exact bad ⟨_,_,_,q⟩

#print axioms counts
#print axioms terminal_above
#print axioms flip_minimum
#print axioms petal_depth
#print axioms flower_depth
#print axioms excludes_to_four
#print axioms petal_or_obstruction
end
end H7PetalKernel
