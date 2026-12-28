import H7ThreeRecovery

/-! Local mark-or-send alternative and the actual chosen three-label lines.
The same chosen line is used globally for an unselected label. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}


def ChoiceLines (F : Region α → Prop) (S : List α) (g : α → Region α) : Prop :=
  ∀ x, x ∉ S → Line F (g x) ∧ g x x ∧ (pick S (g x)).length = 3

theorem Selection.choices (p : Selection F S) : ∃ g, ChoiceLines F S g := by
  have all : ∀ x, ∃ D, x ∉ S → Line F D ∧ D x ∧ (pick S D).length = 3 := by
    intro x
    by_cases h : x ∈ S
    · exact ⟨zero,fun n => False.elim (n h)⟩
    · obtain ⟨D,d⟩ := p.three h
      exact ⟨D,fun _ => d⟩
  exact ⟨fun x => Classical.choose (all x),fun x => Classical.choose_spec (all x)⟩

def Mark (F : Region α → Prop) (S : List α) (M H : Region α) (z : α) : Prop :=
  z ∈ S ∧ NoncoverUnit F M H z

structure Special (F : Region α → Prop) (S : List α) (g : α → Region α)
    (E : Region α) (x : α) : Prop where
  closed : F E
  label : E x
  notCore : ¬ core F E x
  unselected : x ∉ S
  outside : ¬ Incl (g x) E

def specialDest (F : Region α → Prop) (g : α → Region α) (E : Region α) (x : α) :=
  cl F (fun z => E z ∨ g x z)

variable {g : α → Region α}

theorem mark_or_special (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (c : Cover F H E) (nr : Nonretained F H E) :
    (∃ B z, Recovery F E H B ∧ Mark F S E B z ∧ ¬ H z) ∨
      (∃ x, Special F S g E x ∧ ¬ H x) := by
  by_cases h : ∃ z ∈ S, E z ∧ ¬ H z
  · obtain ⟨z,zs,ze,zh⟩ := h
    obtain ⟨B,_,r⟩ := recovery_exists s.good c nr
    exact Or.inl ⟨B,z,r,⟨zs,r.pays s.good s.cap ze zh⟩,zh⟩
  obtain ⟨x,xe,xh⟩ := H7Exchange.outside c.lt
  have sx : x ∉ S := fun xs => h ⟨x,xs,xe,xh⟩
  obtain ⟨line,dx,t⟩ := lines x sx
  refine Or.inr ⟨x,⟨c.high,xe,fun k => xh (k.2 _ c),sx,?_⟩,xh⟩
  intro de
  obtain ⟨u,_,hu,_,du,_,_⟩ := exterior_line s p c.low line dx xh t
  obtain ⟨su,nu⟩ := exterior.mp hu
  exact h ⟨u,su,de _ du,nu⟩

theorem Special.arrives (sp : Special F S g E x) (s : System F)
    (lines : ChoiceLines F S g) (hz : z ∈ pick S (g x)) :
    ¬ E z ∧ step F E z = specialDest F g E x := by
  obtain ⟨line,dx,_⟩ := lines x sp.unselected
  obtain ⟨zs,dz⟩ := picked.mp hz
  have ne : x ≠ z := fun e => sp.unselected (e.symm ▸ zs)
  refine ⟨fun ez => sp.outside (line.force s sp.closed dx dz ne sp.label ez),?_⟩
  apply incl_antisymm
  · intro u h N fn inc
    exact h N fn (fun v hv => hv.elim (fun ev => inc v (Or.inl ev))
      (fun e => e.symm ▸ inc z (Or.inr dz)))
  · intro u h N fn inc
    have nx := inc x (Or.inl sp.label)
    have nz := inc z (Or.inr rfl)
    have dn : Incl (g x) N := line.force s fn dx dz ne nx nz
    exact h N fn (fun v hv => hv.elim (fun ev => inc v (Or.inl ev)) (dn v))

/-- A retaining special sender has two distinct shared incidences at
its actual target. This is the source of the half-budget in §3. -/
theorem Special.shared (sp : Special F S g E x) (s : System F) (p : Selection F S)
    (lines : ChoiceLines F S g) (c : Cover F E M)
    (retain : Incl (core F M) (core F E)) (land : specialDest F g E x = M) :
    ∃ a b, a ∈ pick S (g x) ∧ b ∈ pick S (g x) ∧ a ≠ b ∧
      Shared F M E a ∧ Shared F M E b := by
  have notK : ¬ core F M x := fun k => sp.notCore (retain x k)
  obtain ⟨B,b,nb⟩ := cover_without (c.lt.1 _ sp.label) notK
  obtain ⟨line,dx,sat⟩ := lines x sp.unselected
  obtain ⟨u,v,hu,hv,du,dv,ne⟩ := exterior_line s p b.low line dx nb sat
  have share (t : α) (dt : g x t) (ht : t ∈ ext S B) :
      t ∈ pick S (g x) ∧ Shared F M E t := by
    obtain ⟨ts,nt⟩ := exterior.mp ht
    have pickedT : t ∈ pick S (g x) := picked.mpr ⟨ts,dt⟩
    obtain ⟨et,eq⟩ := sp.arrives s lines pickedT
    have mt : M t := (eq.trans land) ▸ added F E t
    exact ⟨pickedT,mt,et,B,b,fun e => nb (e.symm ▸ sp.label),nt⟩
  exact ⟨u,v,(share _ du hu).1,(share _ dv hv).1,ne,(share _ du hu).2,(share _ dv hv).2⟩

/-- Every nonempty core lies above two genuine points in a lower cover,
and hence in a row of rank at least three. -/
theorem core_point_depth (s : System F) (fm : F M) (k : core F M x) :
    Depth F M 3 := by
  have zm : Proper zero M := ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ k.1)⟩
  obtain ⟨B,b,_⟩ := cofinal s.cap fm s.bottom zm
  obtain ⟨y,my,ny⟩ := H7Exchange.outside b.lt
  have xy : x ≠ y := fun e => ny (e ▸ k.2 _ b)
  have yi : Incl (labels [y]) M := by
    intro z hz
    have : z = y := by simpa [labels] using hz
    exact this.symm ▸ my
  have yn : labels [y] ≠ M := by
    intro e
    have hit : labels [y] x := e.symm ▸ k.1
    exact xy (by simpa [labels] using hit)
  obtain ⟨D,d,i⟩ := cofinal s.cap fm (s.atoms y) ⟨yi,yn⟩
  exact Depth.next (two_depth s d.low (k.2 D d) (i y (by simp [labels])) xy) fm d.lt

theorem core_line_depth (s : System F) (fm : F M) (dk : Depth F (core F M) 2) :
    Depth F M 5 := by
  obtain ⟨x,_,hx,_,_⟩ := two_points dk
  have zm : Proper zero M := ⟨fun _ h => False.elim h,fun e => (show zero x from e.symm ▸ hx.1)⟩
  obtain ⟨B,b,_⟩ := cofinal s.cap fm s.bottom zm
  obtain ⟨y,my,ny⟩ := H7Exchange.outside b.lt
  have es : step F (core F M) y ≠ M := by
    intro e
    have restoreY : cl F (labels [y]) = M :=
      restore (X := [y]) s.good s.cap fm (incl_refl (core F M)) e
    rw [cl_id F (s.atoms y)] at restoreY
    have yx : x = y := by simpa [labels] using (show labels [y] x from restoreY.symm ▸ hx.1)
    exact ny (yx ▸ hx.2 _ b)
  have d : Depth F (step F (core F M) y) 3 :=
    Depth.next dk (step_closed s.good fm (core_le F M) my)
      ⟨step_incl F _ _,fun e => ny ((show core F M y from e.symm ▸ added F _ _).2 _ b)⟩
  have dm := Depth.next d fm ⟨step_le fm (core_le F M) my,es⟩
  exact core_gap s dm dk

theorem low_nonretained (s : System F) (fm : F M)
    (high : ∀ n, Depth F M n → n ≤ 3) (k : core F M x)
    (c : Cover F E M) : Nonretained F E M := by
  intro keep
  have hi := high _ (Depth.next (core_point_depth s c.low (keep _ k)) fm c.lt)
  omega

/-- At rank three a selected letter outside the core always gives a
mark, and any two selected letters include one outside the core. -/
theorem low_mark (s : System F) (fm : F M) (high : ∀ n, Depth F M n → n ≤ 3)
    (k : core F M x) (_xs : x ∈ S) (ys : y ∈ S) (my : M y) (ne : x ≠ y) :
    ∃ E H, Recovery F M E H ∧ Mark F S M H y := by
  have ky : ¬ core F M y := by
    intro r
    have d := two_depth s (core_closed s.good fm) k r ne
    have := high _ (core_line_depth s fm d)
    omega
  obtain ⟨E,c,ey⟩ := cover_without my ky
  obtain ⟨H,_,recH⟩ := recovery_exists s.good c (low_nonretained s fm high k c)
  exact ⟨E,H,recH,ys,recH.pays s.good s.cap my ey⟩

#check mark_or_special
#check Special.shared
#print axioms Selection.choices
#print axioms mark_or_special
#print axioms Special.arrives
#print axioms Special.shared
#print axioms core_point_depth
#print axioms core_line_depth
#print axioms low_nonretained
#print axioms low_mark
end
end H7Three
