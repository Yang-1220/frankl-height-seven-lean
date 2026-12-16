import H7SixPrices

/-! A two-toggle minimum is either core-only (paying at least 48)
or a common generator, which shuts off one directed wing. -/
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


theorem fullUnits {P Q R : Prop} (h : unitI P + unitI Q + unitI R = 3) :
    P ∧ Q ∧ R := by
  have a := unit_range P
  have b := unit_range Q
  have c := unit_range R
  exact ⟨unit_pos.mp (by omega),unit_pos.mp (by omega),unit_pos.mp (by omega)⟩

theorem double_score (e : Shape A [x,y,z] H 2) (m : Double A [x,y,z] H) :
    mass H (val A [x,y,z]) ≤ 0 := by
  have q := mass_le (I:=H) (g:=fun W => val A [x,y,z] W +
      pairCharge (num A W) (num [x,y,z] W))
    (h:=fun W => port A x y z W + port A y z x W + port A z x y W)
    (fun W m=>by rw [directed_eq]; exact (chart e m).2.2.1 (by have := e.rank W m;omega))
  unfold pairCharge at q
  rw [mass_add,mass_add,mass_times,mass_add,mass_add] at q
  obtain ⟨V,v,small,least⟩ := m
  have lo := at_least e.nd v (g:=fun W => if num A W + num [x,y,z] W ≤ 1 then
    57 - 9 * (num A W:Int) - 20 * (num [x,y,z] W:Int) else 0)
    (fun _ _ => by split <;> omega)
  rw [ite_eq_left small] at lo
  have nn : 0 ≤ mass H (fun W => unitI (num A W = 6 ∧ num [x,y,z] W = 0)) :=
    mass_nn (fun _ _ => (unit_range _).1)
  have a := e.port
  have b := e.rot.port
  have c := e.rot.rot.port
  have u := unit_range (oneOn A x y z H)
  have w := unit_range (oneOn A y z x H)
  have t := unit_range (oneOn A z x y H)
  by_cases g : num [x,y,z] V = 0
  · by_cases j : cntOne A x y z H = 3
    · obtain ⟨r,s,_⟩ := fullUnits j
      obtain ⟨U,m,u₁,u₂⟩ := e.pure_meet r s
      have l := at_least e.nd m (g:=fun W => unitI (num A W = 6 ∧ num [x,y,z] W = 0))
        (fun _ _ => (unit_range _).1)
      rw [show unitI (num A U = 6 ∧ num [x,y,z] U = 0) = 1 by simp [unitI,u₁,u₂]] at l
      omega
    · unfold cntOne at j
      omega
  · have gen : V x ∨ V y ∨ V z := by
      by_cases hx : V x
      · exact Or.inl hx
      by_cases hy : V y
      · exact Or.inr (Or.inl hy)
      by_cases hz : V z
      · exact Or.inr (Or.inr hz)
      simp [num_three,hx,hy,hz] at g
    rcases gen with gx|gy|gz
    · have := e.rot.absent (fun W m => least W m x gx)
      omega
    · have := e.rot.rot.absent (fun W m => least W m y gy)
      omega
    · have := e.absent (fun W m => least W m z gz)
      omega

set_option pp.fullNames true
#print axioms double_score

end
end H7SixCore

