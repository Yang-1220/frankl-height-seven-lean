import H7RankFourClaims
import H7ResidualDispatch

/-! Direct, internal, residual: prove coverage from every genuine upper
row. There is no assumed dichotomy or unverified event-generation list. -/
namespace H7RankFourPriority
open FranklGenerators H7Exchange H7RankCap H7Branches H7OrderedMargins
open H7MaskNormalize H7PetalKernel H7PetalSlots H7PureGreedy H7ResidualGreedy
open H7RankFourAccounts H7RankFourClaims H7ResidualSeed Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A M N R T U V : Region α} {r : Rep α} {x y p a : α} {e h : Event α}

def Paid (F : Region α → Prop) (r : Rep α) (e : Event α) :=
  ∃ h, Low F r h ∧ ActiveKey h ∧ (Ordinary F e h ∨ Arrow F e h)

def Remaining (F : Region α → Prop) (e : Event α) (R : Region α) :=
  ∃ p a i j, Raw F e.1 e.2 R p a i j

theorem zero_paid (bot : F zero) (r : Rep α) (v : Vertex F A) :
    Paid F r (A,A) := by
  have fa := depth_closed F v.1
  exact ⟨(A,zero),⟨v,bot,id,id⟩,Or.inl rfl,
    Or.inl ⟨rfl,joint_zero fa,Or.inl (Or.inl rfl)⟩⟩

theorem one_paid (f : Family F L) (s : Supply F r) (v : Vertex F A)
    (fm : F M) (am : Proper A M) (eq : step F A x = M) : Paid F r (A,M) := by
  have fa := depth_closed F v.1
  have j := joint_single fm eq
  have out := j.active fa am.2
  have ax : ¬ A x := fun h => out (force fa h)
  have first : ¬ sing F x (r A).1 := by
    intro v1
    have b := H7Exchange.left F (r A).1 (r A).2
    rw [← s.fixed A v] at b
    exact ax ((s.first A v x v1) ▸ b)
  have second : ¬ sing F x (r A).2 := by
    intro v2
    have b := H7Exchange.right F (r A).1 (r A).2
    rw [← s.fixed A v] at b
    exact ax ((s.second A v x v2) ▸ b)
  exact ⟨(A,sing F x),⟨v,f.singles _,first,second⟩,Or.inr out,
    Or.inl ⟨rfl,j,Or.inl (Or.inr ⟨x,rfl⟩)⟩⟩

theorem debt_pair (hc : ClosedWhenGood F) (cap : Cap F 6)
    (v : Vertex F A) (debt : Debt F A M) : ∃ x y, Minimum F A M [x,y] := by
  obtain ⟨x,mx,ax⟩ := outside debt.strict
  have fm := debt.upper
  have fx := step_closed hc fm debt.strict.1 mx
  have low := step_le fm debt.strict.1 mx
  have d5 := Depth.next v.1 fx (show Proper A (step F A x) from
    ⟨step_incl F A x,fun eq => ax (eq.symm ▸ added F A x)⟩)
  obtain ⟨y,my,ny⟩ := outside (show Proper (step F A x) M from ⟨low,debt.not_one x mx⟩)
  have fy := step_closed hc fm low my
  have eq := complete (n:=4) cap d5 fm fy (step_incl F _ _) (step_le fm low my) ny (added F _ _)
  exact ⟨x,y,two_min debt eq⟩

theorem direct (hc : ClosedWhenGood F) (v : Vertex F A) (debt : Debt F A M)
    (m : Minimum F A M [x,y]) (nx : ¬ pair F x y (r A).1)
    (ny : ¬ pair F x y (r A).2) : Paid F r (A,M) := by
  have j := joint_pair debt.upper m
  have fp := hc _ ⟨M,debt.upper,(cl_le_iff _ debt.upper).mp j.right⟩
  exact ⟨(A,pair F x y),⟨v,fp,nx,ny⟩,Or.inr (j.active (depth_closed F v.1) debt.strict.2),
    Or.inl ⟨rfl,j,Or.inr debt⟩⟩

theorem cannot_hit (hc : ClosedWhenGood F) (debt : Debt F A M)
    (j : Joint F A T M) (eq : T = pair F x y) : ¬ A x := by
  intro ax
  have ty : T y := by rw [eq]; exact H7Exchange.right _ _ _
  have my := j.right _ ty
  have fd := step_closed hc j.real j.left my
  have low := step_incl F A y
  have td : Incl T (step F A y) := by
    rw [eq]
    exact pair_le fd (low _ ax) (added F _ _)
  exact debt.not_one y my (incl_antisymm (step_le j.real j.left my) (j.least _ fd low td))

theorem incoming_cost (hc : ClosedWhenGood F) (j : Joint F A T M)
    (eq : A = pair F p a) (hit : T p) : step F T a = M := by
  have aa : A a := by rw [eq]; exact H7Exchange.right _ _ _
  have ma := j.left _ aa
  have fd := step_closed hc j.real j.right ma
  have low := step_incl F T a
  have ad : Incl A (step F T a) := by
    rw [eq]
    exact pair_le fd (low _ hit) (added F _ _)
  exact incl_antisymm (step_le j.real j.right ma) (j.least _ fd ad low)

theorem internal (hc : ClosedWhenGood F) (pc : PairCap F 4)
    (s : Supply F r) (v : Vertex F A) (debt : Debt F A M)
    (m : Minimum F A M [x,y]) (hit : pair F x y (r A).1 ∨ pair F x y (r A).2)
    (vt : Vertex F T) (sub : Incl (pair F x y) T) (tm : Incl T M) :
    Paid F r (A,M) := by
  have j0 := joint_pair debt.upper m
  have j : Joint F A T M := ⟨debt.upper,j0.left,tm,
    fun D fd ad td => j0.least _ fd ad (incl_trans sub td)⟩
  have eq := s.fixed T vt
  have avoidX := cannot_hit hc debt j eq
  have avoidY := cannot_hit hc debt j (eq.trans (flip_pair _ _ _))
  have one : ∃ z, step F T z = M := by
    rcases hit with t|t
    · exact ⟨_,incoming_cost hc j (s.fixed A v) (sub _ t)⟩
    · exact ⟨_,incoming_cost hc j ((s.fixed A v).trans (flip_pair _ _ _)) (sub _ t)⟩
  have ne : T ≠ M := by
    intro e
    have far : Proper A T := e.symm ▸ debt.strict
    have dep := Depth.next v.1 (depth_closed F vt.1) far
    have bound := pc _ _ (s.distinct T vt) (eq ▸ depth_closed F vt.1) 5 (eq ▸ dep)
    exact Nat.not_succ_le_self 4 bound
  exact ⟨(T,A),⟨vt,depth_closed F v.1,avoidX,avoidY⟩,
    Or.inr (j.swap.active (depth_closed F vt.1) ne),Or.inr ⟨rfl,j.swap,one,v.1⟩⟩

theorem coverage (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (s : Supply F r) (e : Event α) (high : High F e) :
    Paid F r e ∨ ∃ R, Remaining F e R := by
  obtain ⟨A,M⟩ := e
  change Vertex F A ∧ F M ∧ Incl A M at high
  obtain ⟨v,fm,am⟩ := high
  have hc := (counts f bot).good
  by_cases paid : Paid F r (A,M)
  · exact Or.inl paid
  have ne : A ≠ M := by
    intro eq
    subst M
    exact paid (zero_paid bot r v)
  have debt : Debt F A M :=
    ⟨fm,⟨am,ne⟩,fun _ _ eq => paid (one_paid f s v fm ⟨am,ne⟩ eq)⟩
  have block : Blocked F A M (r A).1 (r A).2 := by
    intro i j m
    by_cases x : pair F i j (r A).1
    · exact Or.inl x
    · exact Or.inr (Classical.byContradiction (fun y => paid (direct hc v debt m x y)))
  obtain ⟨x,y,m⟩ := debt_pair hc cap v debt
  have clear : NoInterior F (pair F x y) M := by
    intro T vt sub tm
    exact paid (internal hc (pair_cap f bot cap) s v debt m (block _ _ m) vt sub tm)
  exact Or.inr ⟨pair F x y,(r A).1,(r A).2,x,y,
    ⟨s.fixed A v,v.1,fm,m,rfl,s.first A v,s.second A v,block,clear⟩⟩

theorem classify (f : Family F L) (bot : F zero) (cap : Cap F 6) (s : Supply F r) :
    ∃ (I : List (Event α)) (W : FlowerOf α), I.Nodup ∧
      (∀ e ∈ I, Outflow F W H7ResidualDispatch.AnyPetal e) ∧
      (∀ e, High F e → Paid F r e ∨ e ∈ I) := by
  let I := (highs F L r).filter (fun e => decide (¬ Paid F r e))
  have valid : ∀ e ∈ I, ∃ R, Remaining F e R := by
    intro e m
    have hi := (mem_high f bot s.fixed).mp (List.mem_filter.mp m).1
    have unpaid : ¬ Paid F r e := of_decide_eq_true (List.mem_filter.mp m).2
    exact (coverage f bot cap s e hi).resolve_left unpaid
  let W : FlowerOf α := fun e => if m : e ∈ I then Classical.choose (valid e m) else zero
  have chosen (e : Event α) (m : e ∈ I) : Remaining F e (W e) := by
    simp only [W,dite_eq_left m]
    exact Classical.choose_spec (valid e m)
  refine ⟨I,W,(highs_nd f r).sublist List.filter_sublist,?_,?_⟩
  · intro e m
    obtain ⟨p,a,i,j,raw⟩ := chosen e m
    exact ⟨p,a,i,j,raw,trivial⟩
  · intro e h
    by_cases d : Paid F r e
    · exact Or.inl d
    exact Or.inr (List.mem_filter.mpr ⟨(mem_high f bot s.fixed).mpr h,decide_eq_true d⟩)

#print axioms debt_pair
#print axioms direct
#print axioms internal
#print axioms coverage
#print axioms classify
end
end H7RankFourPriority
