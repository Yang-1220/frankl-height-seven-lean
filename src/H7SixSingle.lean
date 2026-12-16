import H7SixDouble

/-! A one-toggle minimum through a specified label has low residual rank.
The core minimum can have a generator only when not all three complete
double directions occur. Generator minima are distinct when pinned by
the complete singleton traces. The simultaneous prices already account
for all overlaps, including the mixed minima. -/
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


theorem Single.rot (e : Single A [x,y,z] H) : Single A [y,z,x] H := by
  refine ⟨e.empty,?_⟩
  intro W m a w
  obtain ⟨V,v,u,q,r⟩ := e.least W m a w
  exact ⟨V,v,u,by rw [num_rot];exact q,r⟩

theorem gen_min (e : Shape A [x,y,z] H 1) (s : Single A [x,y,z] H) :
    unitI (oneOn A x y z H) ≤ mass H (fun W => unitI (solo x y z W ∧ num A W ≤ 1)) := by
  by_cases q : oneOn A x y z H
  · rw [show unitI (oneOn A x y z H) = 1 by simp [unitI,q]]
    obtain ⟨W,m,⟨wx,wy,wz⟩,_⟩ := q
    obtain ⟨V,v,i,k,r⟩ := s.least W m x wx
    have a : ¬V y := fun h => wy (r W m wx y h)
    have b : ¬V z := fun h => wz (r W m wx z h)
    have l : num A V ≤ 1 := by
      simp [num_three,i,a,b] at k
      unfold low at k; split at k <;> omega
    have j := at_least e.nd v (g:=fun D => unitI (solo x y z D ∧ num A D ≤ 1))
      (fun _ _ => (unit_range _).1)
    rw [show unitI (solo x y z V ∧ num A V ≤ 1) = 1 by simp [unitI,solo,i,a,b,l]] at j
    exact j
  · rw [show unitI (oneOn A x y z H) = 0 by simp [unitI,q]]
    exact mass_nn (fun _ _ => (unit_range _).1)

theorem gen_cost (e : Shape A [x,y,z] H 1) (s : Single A [x,y,z] H) :
    cntOne A x y z H ≤ mass H (fun W => unitI (useGen (num A W) (num [x,y,z] W))) := by
  have v := mass_le (I:=H) (g:=fun W => unitI (solo x y z W ∧ num A W ≤ 1) +
      unitI (solo y z x W ∧ num A W ≤ 1) + unitI (solo z x y W ∧ num A W ≤ 1))
    (h:=fun W => unitI (useGen (num A W) (num [x,y,z] W)))
    (fun W _ => by
      by_cases q : W x <;> by_cases r : W y <;> by_cases t : W z <;>
        simp [num_three,solo,unitI,useGen,q,r,t])
  rw [mass_add,mass_add] at v
  have a := gen_min e s
  have b := gen_min e.rot s.rot
  have c := gen_min e.rot.rot s.rot.rot
  unfold cntOne
  omega

theorem active_core (h : 0 < cntOne A x y z H + cntTwo A x y z H) :
    ∃ W ∈ H, num A W = 6 := by
  apply Classical.byContradiction
  intro h₀
  have one (r t u : α) : ¬oneOn A r t u H := by
    rintro ⟨W,m,_,n⟩
    exact h₀ ⟨W,m,n⟩
  have two (r t u : α) : ¬twoOn A r t u H := by
    rintro ⟨W,m,_,n⟩
    exact h₀ ⟨W,m,n⟩
  simp [cntOne,cntTwo,unitI,one,two] at h

theorem core_min (e : Shape A [x,y,z] H 1) (s : Single A [x,y,z] H)
    (strict : Bool) (allT : strict = true → cntTwo A x y z H = 3)
    (h : 0 < cntOne A x y z H + cntTwo A x y z H) (am : a ∈ A) :
    ∃ V ∈ H, useCore strict (num A V) (num [x,y,z] V) ∧ V a := by
  obtain ⟨W,m,n⟩ := active_core h
  obtain ⟨V,v,i,k,r⟩ := s.least W m a (e.max n _ am)
  have w := e.width _ v
  have p := num_pos am i
  refine ⟨V,v,?_,i⟩
  cases strict with
  | false =>
    simp [useCore]
    unfold low at k
    simp only [Nat.min_def] at k
    split at k
    · omega
    · split at k <;> omega
  | true =>
    obtain ⟨⟨D,d,⟨_,_,dz⟩,nd⟩,⟨E,e₁,⟨_,_,ex⟩,ne⟩,⟨T,t,⟨_,_,ty⟩,nt⟩⟩ :=
      fullUnits (allT rfl)
    have vx : ¬V x := fun h => ex (r _ e₁ (e.max ne _ am) x h)
    have vy : ¬V y := fun h => ty (r _ t (e.max nt _ am) y h)
    have vz : ¬V z := fun h => dz (r _ d (e.max nd _ am) z h)
    refine Or.inl ⟨by simp [num_three,vx,vy,vz],?_⟩
    unfold low at k
    split at k <;> omega

theorem core_cost (e : Shape A [x,y,z] H 1) (s : Single A [x,y,z] H)
    (strict : Bool) (allT : strict = true → cntTwo A x y z H = 3)
    (h : 0 < cntOne A x y z H + cntTwo A x y z H) :
    6 ≤ mass H (fun W => if useCore strict (num A W) (num [x,y,z] W) then
      (num A W:Int) else 0) := by
  let test : Region α → Prop := fun W => useCore strict (num A W) (num [x,y,z] W)
  have lo : mass A (fun _ => 1) ≤ mass A (fun a => mass H
      (fun W => unitI (test W ∧ W a))) := by
    apply mass_le
    intro a m
    obtain ⟨V,v,i,k⟩ := core_min e s strict allT h m
    have g := at_least e.nd v (g:=fun W => unitI (test W ∧ W a))
      (fun _ _ => (unit_range _).1)
    rw [show unitI (test V ∧ V a) = 1 by simp [unitI,test,i,k]] at g
    exact g
  rw [mass_const,e.la,← swap H A (fun W a => unitI (test W ∧ W a))] at lo
  have eq : mass H (fun W => mass A (fun a => unitI (test W ∧ W a))) =
      mass H (fun W => if test W then (num A W:Int) else 0) := by
    apply mass_eq
    intro W _
    by_cases c : test W
    · simp [c,num_mass]
    · simp [c,unitI,mass_zero]
  rw [eq] at lo
  exact lo

theorem single_score (e : Shape A [x,y,z] H 1) (s : Single A [x,y,z] H) :
    mass H (val A [x,y,z]) ≤ 0 := by
  have cmp (t : Bool) := compare_normal e
    (fun W => singleCharge t (num A W) (num [x,y,z] W))
    (fun W m => by
      have k := (chart e m).2.1 (by have := e.rank _ m; omega)
      cases t
      · exact k.1
      · exact k.2)
  have empty : 1 ≤ mass H (fun W => unitI (num A W = 0 ∧ num [x,y,z] W = 0)) := by
    have zz (G : List α) : num G zero = 0 := num_zero.mpr (fun _ _ => id)
    have lb := at_least e.nd s.empty
      (g:=fun W => unitI (num A W = 0 ∧ num [x,y,z] W = 0)) (fun _ _ => (unit_range _).1)
    rw [show unitI (num A zero = 0 ∧ num [x,y,z] zero = 0) = 1 by simp [unitI,zz]] at lb
    exact lb
  have gen := gen_cost e s
  have rng := count_bounds A x y z H
  by_cases h : cntTwo A x y z H = 3
  · obtain ⟨q,r,p⟩ := fullUnits h
    have ones : cntOne A x y z H = 3 := by
      simp [cntOne,unitI,e.meet_one q p,e.rot.meet_one r q,e.rot.rot.meet_one p r]
    have core := core_cost e s true (fun _ => h) (by omega)
    have b := cmp true
    unfold singleCharge at b
    rw [mass_add,mass_add,mass_times,mass_times,mass_times] at b
    simp only [ite_true] at b
    omega
  · have b := cmp false
    unfold singleCharge at b
    rw [mass_add,mass_add,mass_times,mass_times,mass_times] at b
    simp only [Bool.false_eq_true,ite_false] at b
    by_cases q : 0 < cntOne A x y z H + cntTwo A x y z H
    · have core := core_cost e s false (by simp) q
      omega
    · have nn : 0 ≤ mass H (fun W => if useCore false (num A W) (num [x,y,z] W) then
          (num A W:Int) else 0) := mass_nn (fun _ _ => by split <;> omega)
      omega

set_option pp.fullNames true
#print axioms single_score

end
end H7SixCore

