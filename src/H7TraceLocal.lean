import H7TraceGeometry
import H7TraceCert0
import H7TraceCert1
import H7TraceCert2
import H7TraceCert3

/-!
The complete local mask inequality for the R16 terminal version.
All application hypotheses are shown in Base and Witnesses. In particular,
no bound on the cardinality or on the ambient ground size is imposed.
This module does not prove that an actual geometric layer satisfies them.
-/
namespace H7Trace
set_option maxRecDepth 32768
set_option maxHeartbeats 0
variable {j k m seed : Nat} {H : List Nat}

theorem test_from {c : Mode} {L K L' : List Nat}
    (p : visit c L K 0 = true) (eq : L = L') (ini : K = initial c) :
    test c L' = true := by
  subst L'
  subst K
  exact p

theorem single_test_0 {c : Mode} (h : c ∈ singles) :
    test c (cat0.filter (sub c.minimum)) = true := by
  simp only [singles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact test_from cert_0_0_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_0_16_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_0_32_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_0_64_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_0_0_4 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_0_0_8 (by decide +kernel) (by decide +kernel)

theorem single_test_1 {c : Mode} (h : c ∈ singles) :
    test c (cat1.filter (sub c.minimum)) = true := by
  simp only [singles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact test_from cert_1_0_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_1_16_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_1_32_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_1_64_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_1_0_4 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_1_0_8 (by decide +kernel) (by decide +kernel)

theorem single_test_2 {c : Mode} (h : c ∈ singles) :
    test c (cat2.filter (sub c.minimum)) = true := by
  simp only [singles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact test_from cert_2_0_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_2_16_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_2_32_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_2_64_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_2_0_4 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_2_0_8 (by decide +kernel) (by decide +kernel)

theorem double_test (h : m ∈ doubles) :
    test ⟨false,m,0⟩ (catD.filter (sub m)) = true := by
  simp only [doubles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test_from cert_3_0_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_1_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_2_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_4_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_5_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_6_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_8_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_9_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_10_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_16_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_17_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_18_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_20_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_24_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_32_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_33_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_34_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_36_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_40_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_48_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_64_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_65_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_66_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_68_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_72_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_80_0 (by decide +kernel) (by decide +kernel)
  · exact test_from cert_3_96_0 (by decide +kernel) (by decide +kernel)

theorem single_test (h : (⟨true,m,seed⟩ : Mode) ∈ singles) :
    test ⟨true,m,seed⟩ ((cat true j k).filter (sub m)) = true := by
  unfold cat
  simp only [ite_true]
  split
  · split
    · exact single_test_2 h
    · exact single_test_1 h
  · exact single_test_0 h

theorem double_bound (o : Base false j k m H)
    (sz : width m ≤ 2) (pa : m ≠ 3) (xy : m ≠ 12) :
    total gain H ≤ total loss H := by
  have cap := smallDouble (o.rows m o.minimum).1 sz pa xy
  have start : Known H (initial ⟨false,m,0⟩) := by
    simp [initial, Known, o.minimum]
  have z := test_sound _ o.uniq o.meet (c:=⟨false,m,0⟩)
    (by intro h; contradiction) start (catalogue_cover o) (double_test cap)
  simpa [allowance] using z

theorem single_mode_bound (o : Base true j k m H) (wi : Witnesses H)
    (reg : seed = 0 → 14 ∈ H → 4 ∉ H ∧ 8 ∉ H)
    (start : Known H (initial ⟨true,m,seed⟩))
    (h : (⟨true,m,seed⟩ : Mode) ∈ singles) :
    total gain H ≤ total loss H + (if m = 0 then 0 else 8) := by
  have z := test_sound _ o.uniq o.meet (least_ok o wi reg)
    start (catalogue_cover o) (single_test h)
  by_cases hm : m = 0 <;> simpa [allowance,hm] using z

theorem single_bound (o : Base true j k m H)
    (sm : m ∈ [0,16,32,64]) (wi : Witnesses H) :
    total gain H ≤ total loss H + (if m = 0 then 0 else 8) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
  have zero : 14 ∈ H → m = 0 := by
    intro h
    have q := (o.rows 14 h).2.1
    rcases sm with rfl|rfl|rfl|rfl
    · rfl
    · contradiction
    · contradiction
    · contradiction
  by_cases b : 14 ∈ H ∧ 4 ∈ H
  · have zm := zero b.1
    subst m
    apply single_mode_bound (seed:=4) o wi
    · intro h; contradiction
    · simp [initial,Known,b.1,b.2,o.minimum]
    · simp [singles]
  by_cases d : 14 ∈ H ∧ 8 ∈ H
  · have zm := zero d.1
    subst m
    apply single_mode_bound (seed:=8) o wi
    · intro h; contradiction
    · simp [initial,Known,d.1,d.2,o.minimum]
    · simp [singles]
  apply single_mode_bound (seed:=0) o wi
  · intro _ e
    exact ⟨fun p => b ⟨e,p⟩,fun p => d ⟨e,p⟩⟩
  · simp [initial,Known,o.minimum]
  · rcases sm with rfl|rfl|rfl|rfl <;> simp [singles]

#print axioms single_bound
#print axioms double_bound
end H7Trace
