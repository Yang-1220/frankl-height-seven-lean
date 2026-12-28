import H7ThreeTight

/-! A rank budget for private lower covers and the sharp q=5 bound.
No choice of simultaneous witnesses or global matching is assumed. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {U : List (Region α)} {r : Nat}

/-- Starting at any closed floor retained by all covers, we may add
one point private to the leading cover. The resulting step is retained
by every remaining cover. -/
theorem private_steps (s : System F) (fm : F M) (nd : U.Nodup)
    (owners : ∀ E ∈ U, Cover F E M ∧ ∃ z, Private F M E z)
    (da : Depth F A r) (am : Incl A M) (kept : ∀ E ∈ U, Incl A E) :
    U.length + r ≤ 6 := by
  induction U generalizing A r with
  | nil =>
    have h := s.cap _ _ (lift_rank da fm am)
    simpa using h
  | cons E W ih =>
    obtain ⟨out,nw⟩ := List.nodup_cons.mp nd
    obtain ⟨_,z,mz,ez,other⟩ := owners E (by simp)
    have fs := step_closed s.good fm am mz
    have neq : A ≠ step F A z := fun e =>
      ez (kept E (by simp) z (e.symm ▸ added _ _ _))
    have ds := Depth.next da fs ⟨step_incl F A z,neq⟩
    have rest := fun B (hb : B ∈ W) => owners B (List.mem_cons_of_mem E hb)
    have t : ∀ B ∈ W, Incl (step F A z) B := by
      intro B hb
      have cv := (rest B hb).1
      have ne : B ≠ E := fun e => out (e ▸ hb)
      exact step_le cv.low (kept B (List.mem_cons_of_mem E hb)) (other B cv ne)
    have h := ih nw rest ds (step_le fm am mz) t
    rw [List.length_cons]; omega

/-- At five private covers, close the selected core point together with
the entire selected gap of E. The four other private steps force this
closed row to have depth at most two; the selected gap is nonempty,
so the row is a line, giving the sharp two-label bound. -/
theorem private_count (s : System F) (p : Selection F S) (fm : F M)
    (nd : U.Nodup)
    (all : ∀ E ∈ U, Cover F E M ∧ (∃ z ∈ S, M z ∧ ¬ E z) ∧
      ∀ z ∈ S, M z → ¬ E z → Private F M E z)
    (dk : Depth F (core F M) r) :
    U.length + r ≤ 6 ∧
    ((∃ x ∈ S, core F M x) → U.length = 5 → ∀ E ∈ U, (gap S M E).length ≤ 2) := by
  have owners : ∀ E ∈ U, Cover F E M ∧ ∃ z, Private F M E z := by
    intro E he
    obtain ⟨cv,⟨z,hz,mz,ez⟩,pr⟩ := all E he
    exact ⟨cv,z,pr z hz mz ez⟩
  refine ⟨private_steps s fm nd owners dk (core_le _ _)
    (fun E he z hz => hz.2 E (owners E he).1),?_⟩
  rintro ⟨x,hx,kx⟩ five E he
  obtain ⟨cv,⟨z,hz,mz,ez⟩,pr⟩ := all E he
  have ex := kx.2 E cv
  let W := x :: gap S M E
  have sub : Incl (labels W) M := by
    intro a m
    rcases List.mem_cons.mp m with e|h
    · exact e.symm ▸ kx.1
    · exact (gapped.mp h).2.1
  let D := cl F (labels W)
  have fd : F D := s.good _ ⟨M,fm,sub⟩
  have kept : ∀ B ∈ U.erase E, Incl D B := by
    intro B hb
    obtain ⟨ne,b⟩ := nd.mem_erase_iff.mp hb
    have cover := (owners B b).1
    apply (cl_le_iff _ cover.low).mpr
    intro a m
    rcases List.mem_cons.mp m with e|h
    · exact e.symm ▸ kx.2 B cover
    · obtain ⟨sa,ma,ea⟩ := gapped.mp h
      exact (pr a sa ma ea).2.2 B cover ne
  have upper : ∀ n, Depth F D n → n ≤ 2 := by
    intro n d
    have h := private_steps s fm (nd.erase E)
      (fun B hb => owners B (List.mem_of_mem_erase hb))
      d ((cl_le_iff _ fm).mpr sub) kept
    rw [List.length_erase_of_mem he] at h
    omega
  have xd : D x := extensive _ (labels W) x (List.mem_cons_self)
  have zd : D z := extensive _ (labels W) z
    (List.mem_cons_of_mem x (gapped.mpr ⟨hz,mz,ez⟩))
  have xz : x ≠ z := fun e => ez (e ▸ ex)
  have bound := p.thin D ⟨fd,two_depth s fd xd zd xz,upper⟩
  have ns : (gap S M E).Nodup := p.nd.sublist List.filter_sublist
  have nw : W.Nodup :=
    List.nodup_cons.mpr ⟨fun h => (gapped.mp h).2.2 ex,ns⟩
  have inc : W ⊆ pick S D := by
    intro a h
    refine picked.mpr ⟨?_,extensive _ (labels W) a h⟩
    rcases List.mem_cons.mp h with e|t
    · exact e.symm ▸ hx
    · exact (gapped.mp t).1
  have enough := nw.length_le_of_subset inc
  rw [show W = x :: gap S M E from rfl,List.length_cons] at enough
  omega

end
end H7Three
#check H7Three.private_count
#print axioms H7Three.private_steps
#print axioms H7Three.private_count

