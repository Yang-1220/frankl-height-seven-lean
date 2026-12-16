import H7ThreeBook

/-! Route the actual selected exterior labels and the posted special
instructions by their unique destination. The formal top is included
exactly once as a destination and never used as a source. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}

open H7Line
variable {rate : Region α → α → Int}

variable {u : Sheet α} {f : Region α → Sheet α}


def tickets (L : List (Region α)) (S : List α) (E M : Region α) :=
  pick (ext S E) (fun z => dest L E z = M)

theorem ticked : z ∈ tickets L S E M ↔ z ∈ S ∧ ¬ E z ∧ dest L E z = M := by
  simp only [tickets,picked,exterior,and_assoc]

theorem tickets_gap : tickets L S E M ⊆ gap S M E := by
  intro z hz
  obtain ⟨zs,nz,e⟩ := ticked.mp hz
  exact gapped.mpr ⟨zs,ticket_target e,nz⟩

theorem tickets_nd (p : Selection F S) : (tickets L S E M).Nodup :=
  (show (ext S E).Nodup from p.nd.sublist List.filter_sublist).sublist List.filter_sublist

theorem ticket_subset (h : tickets L S E M ≠ []) : Proper E M := by
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr h)
  obtain ⟨_,nz,e⟩ := ticked.mp hz
  have mz := ticket_target e
  exact ⟨e ▸ step_incl (real L) E z,fun eq => nz (eq.symm ▸ mz)⟩

theorem ticket_cover (rows : Rows L 6) (cv : Cover (real L) E M) :
    gap S M E ⊆ tickets L S E M := by
  intro z hz
  obtain ⟨zs,mz,nz⟩ := gapped.mp hz
  exact ticked.mpr ⟨zs,nz,cover_lands rows cv mz nz⟩

theorem ticket_price (s : System (real L)) (lines : ChoiceLines (real L) S g)
    (q : Correct (real L) S g E u) (hx : x ∈ posted (real L) g E M u) :
    pick S (g x) ⊆ tickets L S E M := by
  have sp := q.source x (post_sub hx)
  have land : specialDest (real L) g E x = M := (picked.mp hx).2
  intro z hz
  obtain ⟨nz,e⟩ := sp.arrives s lines hz
  exact ticked.mpr ⟨(picked.mp hz).1,nz,e.trans land⟩

theorem Correct.afford (q : Correct (real L) S g E u) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g) :
    (posted (real L) g E M u).length ≤ (tickets L S E M).length := by
  by_cases h : posted (real L) g E M u = []
  · simp [h]
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr h)
  exact Nat.le_trans (q.post_block M).size
    ((q.source x (post_sub hx)).at_least_three p lines (ticket_price s lines q hx))

theorem route_count {β : Type u} {Y : List β} (nd : Y.Nodup)
    (dest' : α → β) (lands : ∀ x ∈ T, dest' x ∈ Y) :
    (T.length : Int) = mass Y (fun M => ((pick T (fun x => dest' x = M)).length : Int)) := by
  have h : mass T (fun _ => 1) = (T.length : Int) := by
    induction T with
    | nil => simp [mass]
    | cons x T ih =>
      rw [mass_cons,ih (fun t ht => lands t (List.mem_cons_of_mem _ ht))]
      simp; omega
  rw [← h,group_by nd (fun _ => 1) dest' lands]
  apply mass_eq
  intro M _
  rw [tally,Int.one_mul]
  rfl

theorem route_special (rows : Rows L 6) (s : System (real L))
    (lines : ChoiceLines (real L) S g) (q : Correct (real L) S g E u) :
    (u.sends.length : Int) =
      mass (top :: L) (fun M => ((posted (real L) g E M u).length : Int)) := by
  have nd : (top :: L).Nodup := List.nodup_cons.mpr ⟨rows.proper,rows.nodup⟩
  apply route_count nd (specialDest (real L) g E)
  intro x hx
  have sp := q.source x hx
  have n : 0 < (pick S (g x)).length := by rw [(lines x sp.unselected).2.2]; decide
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp n
  have e : dest L E z = specialDest (real L) g E x := (sp.arrives s lines hz).2
  exact e ▸ destination rows E z

theorem route_actual (rows : Rows L 6) (none : tickets L S E top = []) :
    ((ext S E).length : Int) = mass L (fun M => ((tickets L S E M).length : Int)) := by
  apply route_count rows.nodup (dest L E)
  intro z hz
  rcases List.mem_cons.mp (destination rows E z) with e | m
  · have h : z ∈ tickets L S E top := picked.mpr ⟨hz,e⟩
    rw [none] at h
    simp at h
  · exact m

theorem ext_partition (i : Incl E M) (S : List α) :
    (ext S E).length = (ext S M).length + (gap S M E).length := by
  induction S with
  | nil => simp [ext,gap,pick]
  | cons z S ih =>
    unfold ext gap pick at *
    by_cases ez : E z
    · simp [ez,i _ ez] at ih ⊢; omega
    by_cases mz : M z <;> simp [ez,mz] at ih ⊢ <;> omega

theorem incoming_eq (L : List (Region α)) (S : List α) (M : Region α) :
    incoming L S M = mass L (fun E => ((tickets L S E M).length : Int)) := by
  unfold incoming
  have tag : mass S (credits L M) =
      mass S (fun z => mass L (fun E => if ¬ E z ∧ dest L E z = M then 1 else 0)) := by
    apply mass_eq
    intro z _
    unfold credits
    rw [← Int.one_mul ((select L (fun E => ¬ E z ∧ dest L E z = M)).length : Int),← tally]
    apply mass_eq
    intro E _
    by_cases h : ¬ E z ∧ dest L E z = M <;> simp [h]
  rw [tag,swap S L (fun z E => if ¬ E z ∧ dest L E z = M then 1 else 0)]
  apply mass_eq
  intro E _
  have all (T : List α) :
      mass T (fun z => if ¬ E z ∧ dest L E z = M then 1 else 0) =
        ((tickets L T E M).length : Int) := by
    induction T with
    | nil => simp [mass,tickets,ext,pick]
    | cons z T ih =>
      rw [mass_cons,ih]
      by_cases ez : E z <;> by_cases hit : dest L E z = M <;>
        simp [ez,hit,tickets,ext,pick] <;> omega
  exact all S

#check route_special
#check route_actual
#print axioms Correct.afford
#print axioms route_count
#print axioms route_special
#print axioms route_actual
#print axioms ext_partition
#print axioms incoming_eq
end
end H7Three
