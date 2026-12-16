import H7LeafBase
/-! Strict ordered comparison and extraction of a forced terminal triple
or quartet from a single leaf. All original coordinates are toggled. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Exact (F : Region α → Prop) (s : Schedule α) (S U : Region α)
    (H : List (Region α)) : Prop :=
  H.Nodup ∧ H ≠ [] ∧ ∀ W, W ∈ H ↔ Active F s S W U

theorem nonpos {β : Type u} (f : β → Int) (I : List β)
    (le : ∀ t ∈ I, f t ≤ 0) : (I.map f).sum ≤ 0 := by
  induction I with
  | nil => simp
  | cons x I ih =>
    have a := le x (by simp)
    have b := ih (fun t h => le t (List.mem_cons_of_mem x h))
    rw [List.map_cons,List.sum_cons]
    omega

theorem strictSum {β : Type u} (f : β → Int) (I : List β)
    (le : ∀ t ∈ I, f t ≤ 0) (w : β) (mem : w ∈ I) (lt : f w < 0) :
    (I.map f).sum < 0 := by
  induction I with
  | nil => simp at mem
  | cons x I ih =>
    have a := le x (by simp)
    have tail := fun t h => le t (List.mem_cons_of_mem x h)
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with e|m
    · subst w
      have := nonpos f I tail
      omega
    · have := ih tail m
      omega

/-- A single strict layer is enough: no assumption about an ordering chosen
in advance, or the number of empty layers, enters this implication. -/
theorem positive (c : System F L G) (fst : First F s S) (C : Coins α)
    (ok : ∀ q ∈ C, S q.1)
    (live : ∃ W, Active F s S W U)
    (bad : ∀ H, Exact F s S U H → total (price C) H < 0) :
    ∃ J : List α, ∃ H, J.Nodup ∧ Exact F s S (labels J) H ∧
       0 < total (price C) H := by
  obtain ⟨P,K,_,_,keys,groups,identity⟩ :=
      exact_layers c.family.meets fst.cover c.family.nd c.family.exactRows
  have ex : ∀ X ∈ K, Exact F s S X (layer P X) := by
    intro X xk
    obtain ⟨W,hw⟩ := (keys X).mp xk
    have mem := ((groups X).2 W).mpr hw
    exact ⟨(groups X).1,fun e => List.not_mem_nil (e ▸ mem),(groups X).2⟩
  apply Classical.byContradiction
  intro neg
  have le : ∀ X ∈ K, total (price C) (layer P X) ≤ 0 := by
    intro X hx
    obtain ⟨J,nd,rfl⟩ := coords c X
    apply Int.le_of_not_gt
    intro gt
    exact neg ⟨J,_,nd,ex _ hx,gt⟩
  have uk := (keys U).mpr live
  have lt : layered (price C) P K < 0 :=
    strictSum (fun X => total (price C) (layer P X)) K le U uk (bad _ (ex U uk))
  rw [←identity,columns L C ok] at lt
  exact Int.not_lt_of_ge (revenue_nonneg c.family.weak C) lt

theorem testPositive (c : System F L G) (S : Region α) (C : Coins α)
    (ok : ∀ q ∈ C, S q.1)
    (bad : ∀ s, First F s S → ∀ H, Exact F s S zero H → total (price C) H < 0) :
    ∃ s : Schedule α, ∃ J : List α, ∃ H, First F s S ∧ J.Nodup ∧
      Exact F s S (labels J) H ∧ 0 < total (price C) H := by
  obtain ⟨s,t⟩ := schedule_exists F S c.all
  obtain ⟨J,H,nd,ex,pos⟩ := positive c t C ok
    ⟨proj S zero, empty_index.mpr ⟨zero,c.bot,rfl⟩⟩ (bad s t)
  exact ⟨s,J,H,t,nd,ex,pos⟩

def one (p : α) : Coins α := [(p,1)]
theorem one_score (p : α) (W : Region α) :
    price (one p) W = if W p then 1 else -1 := by
  by_cases h : W p <;> simp [one,price,h]

theorem noLeafAtPred (pb : sing F p b)
    (act : Active F s (labels [p]) W (labels [b])) : ¬ W p := by
  obtain ⟨g⟩ := act
  obtain ⟨N,fn,wn,nb,_⟩ := g.branches.off b (by simp)
  exact fun wp => nb (force fn (wn p wp) b pb)

theorem leaf_cases (act : Active F s (labels [p]) W U) :
    W=zero ∨ W=labels [p] := by
  by_cases hp : W p
  · exact Or.inr (incl_antisymm (subset_retained act) (incl_one.mpr hp))
  · left
    apply incl_antisymm _ (fun _ h => False.elim h)
    intro x hx
    have eq : x=p := by simpa [labels] using subset_retained act x hx
    exact hp (eq ▸ hx)

theorem one_bound (p : α) (nd : H.Nodup)
    (choices : ∀ W ∈ H, W=zero ∨ W=labels [p]) :
    total (price (one p)) H =
      (if labels [p] ∈ H then (1:Int) else 0) - (if zero ∈ H then 1 else 0) := by
  have ne : zero ≠ labels [p] := fun e =>
    (show ¬ zero p from id) (e.symm ▸ (show labels [p] p by simp [labels]))
  induction H with
  | nil => simp [total]
  | cons W H ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have recu := ih tail (fun T h => choices T (List.mem_cons_of_mem W h))
    rw [show total (price (one p)) (W::H) =
         price (one p) W + total (price (one p)) H by simp [total],recu,one_score]
    rcases choices W (by simp) with e|e
    · subst W
      simp [ne.symm,out,zero] <;> omega
    · subst W
      simp [ne,out,labels] <;> omega

theorem forced_of_positive (c : System F L G) (lp : Leaf F p) (fst : First F s (labels [p]))
    (nd : J.Nodup) (ex : Exact F s (labels [p]) (labels J) H)
    (pos : 0 < total (price (one p)) H) :
    (J.length=3 ∨ J.length=4) ∧ Forced F p J := by
  rw [one_bound p ex.1 (fun W m => leaf_cases ((ex.2.2 _).mp m))] at pos
  have ph : labels [p] ∈ H := by split at pos <;> split at pos <;> first | assumption | omega
  have nz : zero ∉ H := by intro z; rw [ite_eq_left ph,ite_eq_left z] at pos; omega
  have act := (ex.2.2 _).mp ph
  have hit : cl F (labels J) p := by
    apply Classical.byContradiction
    intro no
    obtain ⟨m,_,_⟩ := least_trace c.good c.family.meets act (V:=zero) (fun _ h => False.elim h)
    have eq : proj (labels [p]) (anchor F zero (labels J)) = zero := by
      apply incl_antisymm _ (fun _ h => False.elim h)
      intro x hx
      have e : x=p := by simpa [labels] using hx.1
      apply no
      subst x
      intro T ft it
      exact hx.2 T ft (fun y h => h.elim (fun f => False.elim f) (it y))
    exact nz ((ex.2.2 zero).mpr (eq ▸ m))
  have hi := active_bound c nd act (incl_refl (labels [p])) (d_leaf c lp)
  have lo : 3 ≤ J.length := by
    match J with
    | [] => exact False.elim (hit zero c.bot (by simp [Incl,labels]))
    | [x] =>
      have eq := term c lp x hit
      have cx := exterior fst act (x:=x) (by simp [labels])
      exact False.elim (cx (by simp [labels,eq]))
    | [x,y] =>
      have ne : x ≠ y := by simpa using nd
      exact False.elim (leaf_double c lp ne act (by simp [labels]) hit)
    | _::_::_::_ => simp
  refine ⟨by omega,⟨nd,?_,?_⟩,hit⟩
  · obtain ⟨g⟩ := act
    obtain ⟨T,ft,eq,on⟩ := g.branches.allOn
    have hp : proj (labels [p]) T p := eq.symm ▸ (show labels [p] p by simp [labels])
    exact ⟨T,ft,hp.2,on⟩
  · obtain ⟨g⟩ := act
    exact g.branches.off.lift

theorem forced_three_or_four (c : System F L G) (lp : Leaf F p) :
    ∃ J : List α, (J.length=3 ∨ J.length=4) ∧ (∀ t ∈ J, Terminal F t) ∧ Forced F p J := by
  obtain ⟨s,t⟩ := schedule_exists F (labels [p]) c.all
  have lp0 := lp
  obtain ⟨b,ne,pb⟩ := lp
  have act := terminal_single t c.bot (c.family.singles b)
    (fun x m => (show x=p by simpa [labels] using m).symm ▸ term c lp0)
    (by simp [labels,ne]) c.stars
  have bad : ∀ H, Exact F s (labels [p]) (labels [b]) H → total (price (one p)) H < 0 := by
    intro H ex
    have neg : ∀ W ∈ H, price (one p) W < 0 := by
      intro W hw
      rw [one_score,ite_eq_right (noLeafAtPred pb ((ex.2.2 _).mp hw))]
      omega
    exact strictSum _ H (fun W hw => Int.le_of_lt (neg W hw)) zero
      ((ex.2.2 _).mpr act) (neg _ ((ex.2.2 _).mpr act))
  obtain ⟨J,H,nd,ex,pos⟩ := positive c t (one p) (by simp [one,labels]) ⟨_,act⟩ bad
  obtain ⟨len,f⟩ := forced_of_positive c lp0 t nd ex pos
  obtain ⟨I,e,ts,fr⟩ := terminalize c lp0 f
  exact ⟨I,by omega,ts,fr⟩

#print axioms positive
#print axioms forced_three_or_four
end
end H7Leaf

