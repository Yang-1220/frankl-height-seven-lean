import H7MixedLift

/-! A positive lifted index must be an original double. Reprojecting the
same strategies onto the original quartet does not discard their toggle
coordinates or discard distinct witnesses. -/
namespace H7Mixed
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel
open H7FourBase H7FourProduce H7TripleBridge H7PetalSlots Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {D E U V M A T : Region α} {H L K : List (Region α)} {P : List (Token α)}
variable {G J : List α} {p a i j x y z b c : α}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable (l : Lifted F M p a i j x y)

theorem reproject (l : Lifted F M p a i j x y)
    (live : Active F s (S (quad l)) (flower (quad l)) U) :
    Active F s (labels [p,a,i,j]) (labels [a,i,j]) U := by
  obtain ⟨st⟩ := live
  refine ⟨⟨st.inside,st.run,st.real,?_,st.bit,st.causal⟩⟩
  intro t
  have na : (st.run t) a := st.contains _ _ (by simp [flower,quad,labels])
  have nx : (st.run t) x := st.contains _ _ (by simp [flower,quad,labels])
  have ny : (st.run t) y := st.contains _ _ (by simp [flower,quad,labels])
  have ni := force (st.real t) nx _ l.xi
  have nj := force (st.real t) ny _ l.yj
  have np : ¬ st.run t p := by
    intro hit
    have mem : flower (quad l) p :=
      st.trace t ▸ (show proj (S (quad l)) (st.run t) p from ⟨by simp [S,quad,labels],hit⟩)
    exact (List.nodup_cons.mp l.distinct).1 mem
  apply incl_antisymm
  · intro z hz
    exact (List.mem_cons.mp hz.1).resolve_left (fun e => np (e ▸ hz.2))
  · intro z hz
    refine ⟨List.mem_cons_of_mem _ hz,?_⟩
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> assumption

theorem no_lifted_triple (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (l : Lifted F M p a i j x y)
    (live : Active F s (S (quad l)) (flower (quad l)) (labels J))
    (nd : J.Nodup) (three : J.length = 3) : False := by
  obtain ⟨st⟩ := live
  have hc := (counts f bot).good
  have fd := (st.branches.base hc).1
  have x0 : flower (quad l) x := by simp [flower,quad,labels]
  have y0 : flower (quad l) y := by simp [flower,quad,labels]
  have inc := pair_le fd (extensive F _ x x0) (extensive F _ y y0)
  have dep := climb (l.deep f bot cap) fd inc
  have out := st.branches.rank hc cap nd dep
  omega

/-- An honest off branch gives two strict increments over any common
closed subrow, even when its points are *not* retained letters. -/
theorem not_in_pair (hc : ClosedWhenGood F) (pc : PairCap F 4)
    (l : Lifted F M p a i j x y)
    (live : Active F s (S (quad l)) (flower (quad l)) (labels [b,c]))
    (ne : b ≠ c) (fw : F (pair F b c)) (d : Depth F D 3)
    (inW : Incl D (pair F b c))
    (all : ∀ N, F N → N a → N x → N y → Incl D N) : False := by
  obtain ⟨st⟩ := live
  have off : OffRows F D [b,c] := by
    intro k mem
    obtain ⟨N,fn,w,no,rest⟩ := st.branches.off k mem
    exact ⟨N,fn,all N fn (w _ (by simp [flower,quad,labels]))
      (w _ (by simp [flower,quad,labels])) (w _ (by simp [flower,quad,labels])),no,rest⟩
  have nd : [b,c].Nodup := by simp [ne]
  obtain ⟨dg,sub⟩ := depth_grow hc d fw inW (extensive F (labels [b,c])) off nd
  have bad := pc _ _ ne fw _ (climb dg fw sub)
  simp at bad

theorem convert (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (l : Lifted F M p a i j x y) (active : Positive F s (quad l) U) :
    Double F s p a i j U ∧ j = y := by
  have live := reproject l active.live
  have hc := (counts f bot).good
  have pc := pair_cap f bot cap
  obtain ⟨act,np,core,side,br⟩ := active
  rcases br with ⟨b,c,ne,eq,d4,_⟩|⟨b,c,t,nd,eq⟩
  · subst U
    change pair F b c a at core
    change pair F b c x ∨ pair F b c y at side
    change Depth F (pair F b c) 4 at d4
    have fw := depth_closed F d4
    have nox : ¬ pair F b c x := fun wx =>
      not_in_pair hc pc l act ne fw (l.strong f bot) (pair_le fw core wx)
        (fun _ fn na nx _ => pair_le fn na nx)
    have wy := side.resolve_left nox
    have wj := force fw wy _ l.yj
    have ni : ¬ pair F b c i := fun wi =>
      not_in_pair hc pc l act ne fw (l.toRaw.rdepth f bot cap) (pair_le fw wi wj)
        (fun _ fn _ nx ny => l.old fn nx ny)
    have jy : j = y := by
      apply Classical.byContradiction
      intro n
      have nd := l.distinct
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
      have d := raised f bot l.ta l.ty (by grind) l.yj n
      exact not_in_pair hc pc l act ne fw d (pair_le fw core wy)
        (fun _ fn na _ ny => pair_le fn na ny)
    exact ⟨⟨live,np,core,Or.inr wj,fun bad => ni bad.1,d4,b,c,ne,rfl⟩,jy⟩
  · subst U
    exact (no_lifted_triple f bot cap l act nd rfl).elim

theorem doubles (f : Family F L) (stars : Stars F) (bot : F zero) (cap : Cap F 6)
    (ng : G.Nodup) (all : ∀ t, t ∈ G) (l : Lifted F M p a i j x y) :
    (∃ (s : Schedule α) (K : List (Region α)), K.Nodup ∧ G.length ≤ K.length + 3 ∧
      ∀ U ∈ K, Double F s p a i j U) ∧ j = y := by
  obtain ⟨s,K,_,nk,big,live⟩ := produce_shape (quad l) f stars bot ng all
    (quad_terms l) (lifted_shape l f bot cap)
  have c := fun U m => convert f bot cap l (live U m)
  have four := l.nd.length_le_of_subset (l₂:=G) (fun t _ => all t)
  simp only [List.length_cons,List.length_nil] at four
  have pos : 0 < K.length := by omega
  obtain ⟨U,m⟩ := List.length_pos_iff_exists_mem.mp pos
  exact ⟨⟨s,K,nk,big,fun U m => (c U m).1⟩,(c U m).2⟩

/-- No minimum of this form can have two nonterminal generators. -/
theorem at_least_one_terminal (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ t, t ∈ G)
    (b : Raw F M p a i j) : Terminal F i ∨ Terminal F j := by
  by_cases ti : Terminal F i
  · exact Or.inl ti
  obtain ⟨x,y,l⟩ := lifts b f stars bot cap ti
  have jy := (doubles f stars bot cap ng all l).2
  exact Or.inr (jy.symm ▸ l.ty)

set_option pp.fullNames true
#print axioms reproject
#print axioms no_lifted_triple
#print axioms not_in_pair
#print axioms convert
#print axioms doubles
#print axioms at_least_one_terminal
end
end H7Mixed
