import H7SixSingle

/-! Final contradiction from the original rows. The inventory, ordering,
decomposition, non-reuse of layers and strict empty contribution are derived
here; the endpoint has no hypotheses about available budget or routing. -/
namespace H7SixCore
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo H7Three
open H7Branches H7Ordered H7OrderedBasis H7Line Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)}
variable {D E M R W V U B : Region α} {A X S G J Y : List α}
variable {a b c x y z : α} {k d : Nat} {s : Schedule α}
set_option maxHeartbeats 1100000
set_option maxRecDepth 16384


theorem extend_inventory (atoms : ∀ x, labels [x] ∈ L) (nd : S.Nodup)
    (n : Nat) (budget : L.length ≤ S.length + n) : ∃ G : List α, G.Nodup ∧ ∀ x, x ∈ G := by
  induction n generalizing S with
  | zero =>
    refine ⟨S,nd,fun x => Classical.byContradiction (fun out => ?_)⟩
    have b := selection_bound atoms (List.nodup_cons.mpr ⟨out,nd⟩)
    rw [List.length_cons] at b
    omega
  | succ n ih =>
    by_cases h : ∃ x, x ∉ S
    · obtain ⟨x,out⟩ := h
      exact ih (List.nodup_cons.mpr ⟨out,nd⟩) (by rw [List.length_cons]; omega)
    · exact ⟨S,nd,fun x => Classical.byContradiction (fun out => h ⟨x,out⟩)⟩

theorem Exact.bound (e : Exact F s A [x,y,z] J H) (f : Frame F M A [x,y,z]) :
    mass H (val A [x,y,z]) ≤ 0 := by
  cases J with
  | nil => exact Int.le_of_lt (zero_score (e.shape f) (e.basics f).2)
  | cons a J =>
    cases J with
    | nil => exact single_score (e.shape f) (e.single f)
    | cons b J =>
      cases J with
      | nil => exact double_score (e.shape f) (e.double f)
      | cons c J => exact high_score (e.shape f) (by simp)

theorem Frame.negative (f : Frame (real L) M A [x,y,z]) (nd : L.Nodup)
    (bottom : zero ∈ L) (ng : G.Nodup) (all : ∀ x, x ∈ G) :
    total (val A [x,y,z]) (L.map (proj (retain A [x,y,z]))) < 0 := by
  obtain ⟨s,first⟩ := H7OrderedMargins.schedule_exists (real L) (retain A [x,y,z]) all
  obtain ⟨P,K,_,nk,keys,groups,summation⟩ := exact_layers f.meet first.cover nd
    (fun _ => Iff.rfl)
  have zK : zero ∈ K := (keys zero).mpr ⟨_,empty_index.mpr ⟨zero,bottom,rfl⟩⟩
  have lo : mass K (fun U => mass (layer P U) (val A [x,y,z])) ≤
      mass K (fun U => if U = zero then -1 else 0) := by
    apply mass_le
    intro U u
    have live : layer P U ≠ [] := by
      obtain ⟨W,w⟩ := (keys U).mp u
      exact List.ne_nil_of_mem ((groups U).2 W |>.mpr w)
    by_cases h : U = zero
    · rw [ite_eq_left h]
      have e : Exact (real L) s A [x,y,z] [] (layer P U) := by
        refine ⟨(groups U).1,live,?_,by simp⟩
        have eq : labels ([] : List α) = U := by rw [h]; funext t; simp [labels,zero]
        rw [eq]
        exact (groups U).2
      have := zero_score (e.shape f) (e.basics f).2
      omega
    · rw [ite_eq_right h]
      have e : Exact (real L) s A [x,y,z] (pick G U) (layer P U) := by
        refine ⟨(groups U).1,live,?_,ng.sublist List.filter_sublist⟩
        have eq : labels (pick G U) = U := by
          funext t
          exact propext (picked.trans (and_iff_right (all t)))
        rw [eq]
        exact (groups U).2
      exact e.bound f
  rw [spike nk,ite_eq_left zK] at lo
  rw [summation]
  exact Int.lt_of_le_of_lt lo (by decide)

theorem Frame.nonnegative (f : Frame (real L) M A X) (weak : Weak L) :
    0 ≤ total (val A X) (L.map (proj (retain A X))) := by
  have eq : mass L (fun D => 2 * val A X (proj (retain A X) D)) =
      mass L (fun D => 9 * score A D + 20 * score X D) := by
    apply mass_eq
    intro D _
    have a : num A (proj (retain A X) D) = num A D :=
      num_eq (fun _ m => ⟨fun h => h.2,fun h => ⟨Or.inl m,h⟩⟩)
    have b : num X (proj (retain A X) D) = num X D :=
      num_eq (fun _ m => ⟨fun h => h.2,fun h => ⟨Or.inr m,h⟩⟩)
    have sc (B : List α) : score B D = 2 * (num B D:Int) - (B.length:Int) := rfl
    rw [val,a,b,sc,sc,f.la,f.lx]
    omega
  rw [mass_times,mass_add,mass_times,mass_times] at eq
  have aa := original weak A
  have bb := original weak X
  have nn : 0 ≤ mass L (fun D => val A X (proj (retain A X) D)) := by omega
  rw [total,List.map_map]
  exact nn

theorem core_five (rows : Rows L 6) (weak : Weak L) (bottom : zero ∈ L)
    (atoms : ∀ x, labels [x] ∈ L) (pc : PairCap (real L) 3) (mm : M ∈ L)
    (dk : Depth (real L) (core (real L) M) 3)
    (p : Selection (real L) S) : (pick S (core (real L) M)).length ≤ 5 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨A,X,f⟩ := frame_exists rows bottom atoms pc mm dk p h
  obtain ⟨G,ng,all⟩ := extend_inventory atoms (S:=[]) (by simp) L.length (by simp)
  have lx := f.lx
  obtain _|⟨x,_|⟨y,_|⟨z,_|⟨u,U⟩⟩⟩⟩ := X <;> simp at lx
  exact Int.not_lt.mpr (f.nonnegative weak) (f.negative rows.nodup bottom ng all)

set_option pp.fullNames true
#check core_five
#print axioms core_five

end
end H7SixCore

