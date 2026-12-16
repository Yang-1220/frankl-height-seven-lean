import H7LeafMask

/-! Shared rank and minimum-trace facts for terminal alphabets. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a t : α}

theorem label_off (c : System F L G) (lp : Leaf F p)
    (tx : Terminal F x) (ne : p ≠ x) : Depth F (pair F p x) 3 :=
  d_pair c lp (fun h => ne (tx _ h).symm)

theorem termPair (c : System F L G) (ty : Terminal F y) (ne : x ≠ y) :
    Depth F (pair F x y) 2 :=
  rise (d_one c x) (c.counts.pair ne) (force (c.counts.pair ne) (left F x y))
      (fun e => ne (ty _ e).symm) (right F x y)

theorem Independent.upper (ind : Independent F p I) (c : System F L G)
    (lp : Leaf F p) (sub : ∀ x ∈ J, x ∈ I) (nd : J.Nodup) (ft : F T)
    (tp : T p) (on : ∀ x ∈ J, T x) : Depth F T (2 + J.length) := by
  have q := depth_grow c.good (d_leaf c lp) ft (force ft tp) on (ind.off.weaken sub) nd
  exact depth_mono q.1 ft q.2

theorem Independent.bound (ind : Independent F p I) (c : System F L G)
    (lp : Leaf F p) (sub : ∀ x ∈ J, x ∈ I) (nd : J.Nodup) {M : List α}
    (act : Active F s S W (labels M)) (dd : M.Nodup)
    (wp : W p) (on : ∀ x ∈ J, W x) : 2+J.length+M.length ≤ 6 := by
  have g := Classical.choice act
  have fw := (g.branches.base c.good).1
  exact g.branches.rank c.good c.cap dd
    (ind.upper c lp sub nd fw (extensive F W p wp)
      (fun x m => extensive F W x (on x m)))

theorem single_sep (c : System F L G) (lp : Leaf F p)
    (tx : Terminal F x) (ne : p ≠ x)
    (act : Active F s S W (labels [h])) (wp : W p) (wx : W x) :
    ¬ pair F p h x ∧ ¬ pair F x h p := by
  obtain ⟨g⟩ := act
  obtain ⟨M,fm,eq,on⟩ := g.branches.allOn
  obtain ⟨N,fn,wn,nh,_⟩ := g.branches.off h (by simp)
  have wm : Incl W M := by rw [←eq]; exact fun _ a => a.2
  have mh := on h (by simp)
  have d := label_off c lp tx ne
  have no : ¬ pair F p x h := fun hh => nh (pair_le fn (wn _ wp) (wn _ wx) _ hh)
  constructor
  · intro phx
    have fp := pair_closed c.good fm (wm _ wp) mh
    have e := saturation c.pc d (show p ≠ h from fun q => nh (q ▸ wn _ wp))
      fp (pair_le fp (left F p h) phx)
    exact no (e.symm ▸ right F p h)
  · intro xhp
    have fp := pair_closed c.good fm (wm _ wx) mh
    have e := saturation c.pc d (show x ≠ h from fun q => nh (q ▸ wn _ wx))
      fp (pair_le fp xhp (left F x h))
    exact no (e.symm ▸ right F x h)

theorem single_restrict (c : System F L G)
    (act : Active F s S W (labels [h])) (wx : W x) :
    Active F s S (proj W (pair F x h)) (labels [h]) := by
  obtain ⟨g⟩ := act
  have fp := pair_closed c.good (g.real ones) (g.contains ones x wx)
    ((g.bit ones h (by simp [labels])).mpr trivial)
  exact g.restrict c.family.meets fp (incl_one.mpr (right F x h))

theorem single_leaf (c : System F L G) (lp : Leaf F p)
    (terms : ∀ x, S x → Terminal F x)
    (act : Active F s S W (labels [h])) (wp : W p) :
    Active F s S (labels [p]) (labels [h]) := by
  have q := single_restrict c act wp
  have e : proj W (pair F p h) = labels [p] := by
    apply incl_antisymm
    · intro x hx
      have tx := terms _ (subset_retained act x hx.1)
      have eq : x=p := Classical.byContradiction fun ne =>
        (single_sep c lp tx (Ne.symm ne) act wp hx.1).1 hx.2
      simp [labels,eq]
    · exact (incl_one (W:=proj W (pair F p h)) (x:=p)).mpr ⟨wp,left F p h⟩
  exact e ▸ q

theorem single_isolate (c : System F L G) (lp : Leaf F p)
    (tx : Terminal F x) (ne : p ≠ x)
    (act : Active F s S (labels [p,x]) (labels [h])) :
    Active F s S (labels [x]) (labels [h]) := by
  have q := single_restrict c act (x:=x) (by simp [labels])
  have no := (single_sep c lp tx ne act (by simp [labels]) (by simp [labels])).2
  have e : proj (labels [p,x]) (pair F x h) = labels [x] := by
    apply incl_antisymm
    · intro y hy
      rcases List.mem_cons.mp hy.1 with eq|m
      · exact False.elim (no (eq ▸ hy.2))
      · exact m
    · exact (incl_one (W:=proj (labels [p,x]) (pair F x h)) (x:=x)).mpr
        ⟨by simp [labels],left F x h⟩
  exact e ▸ q

theorem min_pair_projection (c : System F L G)
    (act : Active F s S W (labels [i,j])) :
    Active F s S (proj S (pair F i j)) (labels [i,j]) ∧
    Incl (proj S (pair F i j)) W := by
  have z := least_trace c.good c.family.meets act (V:=zero) (fun _ t => False.elim t)
  have a : anchor F zero (labels [i,j]) = pair F i j :=
    congrArg (cl F) (funext fun x => false_or (labels [i,j] x))
  rw [a] at z
  exact ⟨z.1,z.2.2 _ act (fun _ t => False.elim t)⟩

theorem min_pair_cases (c : System F L G) (ne : i ≠ j)
    (terms : ∀ x, S x → Terminal F x) (act : Active F s S W (labels [i,j])) :
    Active F s S zero (labels [i,j]) ∨
    ∃ a, S a ∧ ¬ Leaf F a ∧ pair F i j a ∧ Active F s S (labels [a]) (labels [i,j]) := by
  have ma := (min_pair_projection c act).1
  by_cases e : proj S (pair F i j) = zero
  · exact Or.inl (e ▸ ma)
  right
  obtain ⟨a,ha⟩ : ∃ a, proj S (pair F i j) a := by
    apply Classical.byContradiction
    intro no
    exact e (incl_antisymm (fun x h => False.elim (no ⟨x,h⟩)) (fun _ h => False.elim h))
  have eq : proj S (pair F i j) = labels [a] := by
    apply incl_antisymm
    · intro y hy
      have same : a=y := by
        apply Classical.byContradiction
        intro neq
        have sub : Incl (labels [a,y]) (proj S (pair F i j)) := by
          intro t m
          simp [labels] at m
          exact m.elim (fun q => q.symm ▸ ha) (fun q => q.symm ▸ hy)
        have h := min_double c ne ma sub (termPair c (terms y hy.1) neq)
          (fun t mt => (sub t mt).2)
        omega
      simp [labels,same]
    · exact incl_one.mpr ha
  exact ⟨a,ha.1,fun la => leaf_double c la ne ma ha ha.2,ha.2,eq ▸ ma⟩

theorem double_forces (act : Active F s S W (labels [i,j]))
    (sa : S a) (hit : pair F i j a) : W a := by
  obtain ⟨g⟩ := act
  obtain ⟨N,fn,e,on⟩ := g.branches.allOn
  have ha : proj S N a := ⟨sa,pair_le fn (on i (by simp)) (on j (by simp)) _ hit⟩
  exact e ▸ ha

/-- The second double projection cannot use a leaf or predecessor switch.
This is what lets the six-letter alphabet be entirely terminal. -/
theorem isolate_first (c : System F L G) (lp : Leaf F p)
    (ta : Terminal F a) (na : ¬ Leaf F a)
    (act : Active F s S W (labels [i,j])) (wp : W p) (wa : W a)
    (ne : i ≠ j) (hit : pair F i j a) : Terminal F i ∧ ¬ Leaf F i := by
  have depth : Depth F (pair F i j) 3 :=
    depth_over c (by simp [ne] : [i,j].Nodup) act (incl_one.mpr wa) (d_one c a)
      (c.counts.pair ne) (incl_one.mpr hit) (fun t ht => extensive F (labels [i,j]) t ht)
  obtain ⟨g⟩ := act
  have out := g.branches.off.lift.out (by simp : i ∈ [i,j])
  have ip : ¬ sing F p i := by
    have on : Incl (labels [p]) W := incl_one.mpr wp
    exact fun h => out (h _ (g.branches.base c.good).1 (incl_trans on (extensive F W)))
  have impossible : ∀ t, Leaf F t → sing F t i → False := by
    intro t lt hti
    have ntj : t ≠ j := by
      intro eq
      subst t
      obtain ⟨N,fn,_,ni,other⟩ := g.branches.off i (by simp)
      exact ni (force fn (other j (by simp) (Ne.symm ne)) _ hti)
    have fy := c.counts.pair ntj
    have eq := saturation c.pc depth ntj fy
      (pair_le fy (force fy (left F t j) _ hti) (right F t j))
    have tt : pair F i j t := eq.symm ▸ left F t j
    have nta : t ≠ a := fun q => na (q ▸ lt)
    have eq' := saturation c.pc (label_off c lt ta nta) ne
      (c.counts.pair ne) (pair_le (c.counts.pair ne) tt hit)
    obtain ⟨N,fn,wn,nj,other⟩ := g.branches.off j (by simp)
    have tn : N t := (replace c lp ip hti fn (wn p wp)).mp (other i (by simp) ne)
    exact nj (pair_le fn tn (wn a wa) j (eq'.symm ▸ right F i j))
  refine ⟨?_,fun li => impossible i li (single_self F i)⟩
  intro y hy
  exact Classical.byContradiction fun n => impossible y ⟨i,n,hy⟩ hy

#print axioms single_leaf
#print axioms min_pair_cases
#print axioms isolate_first
end
end H7Leaf

