import H7SixBlocks

/-! Three directed generator pairs, and the intersection charges from
an active full-core single-generator trace. -/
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


def solo (x y z : α) (D : Region α) := D x ∧ ¬ D y ∧ ¬ D z
def duo (x y z : α) (D : Region α) := D x ∧ D y ∧ ¬ D z

def short (A : List α) (x y z : α) (D : Region α) := duo x y z D ∧ num A D ≤ 3
def group (A : List α) (x y z : α) (D : Region α) : Int :=
  if short A x y z D then 9 * (num A D : Int) - 17 else 0

def plusOne (A : List α) (x y z : α) (D : Region α) :=
  unitI (solo x y z D ∧ num A D = 6)
def plusTwo (A : List α) (x y z : α) (D : Region α) :=
  unitI (duo x y z D ∧ num A D = 6)

def oneOn (A : List α) (x y z : α) (H : List (Region α)) :=
  ∃ D ∈ H, solo x y z D ∧ num A D = 6
def twoOn (A : List α) (x y z : α) (H : List (Region α)) :=
  ∃ D ∈ H, duo x y z D ∧ num A D = 6

def gain (A : List α) (x y z : α) (D : Region α) :=
  short A x y z D ∧ 2 ≤ num A D
def covers (A : List α) (x y z : α) (D : Region α) :=
  solo x y z D ∧ 2 ≤ num A D ∧ num A D ≤ 3
def port (A : List α) (x y z : α) (D : Region α) :=
  group A x y z D + 17 * plusOne A x y z D - 10 * unitI (covers A x y z D)
def lane (A : List α) (x y z : α) (D : Region α) :=
  group A x y z D + 17 * plusOne A x y z D + 37 * plusTwo A x y z D

theorem num_three (x y z : α) (D : Region α) :
    num [x,y,z] D = (if D x then 1 else 0) + (if D y then 1 else 0) + (if D z then 1 else 0) := by
  by_cases a : D x <;> by_cases b : D y <;> by_cases c : D z <;> simp [num,pick,a,b,c]

theorem num_rot (x y z : α) (D : Region α) : num [y,z,x] D = num [x,y,z] D := by
  rw [num_three,num_three]; omega

theorem Shape.rot (e : Shape A [x,y,z] H d) : Shape A [y,z,x] H d := by
  have nt := e.nx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nt
  refine ⟨e.na,e.la,?_,rfl,?_,e.nd,e.meet,?_,e.width,?_,?_,e.overlap⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]; grind
  · intro t m h
    exact e.dis _ m (by simpa [or_comm,or_assoc,or_left_comm] using h)
  · intro D m t h
    simpa [retain,or_comm,or_assoc,or_left_comm] using e.inside D m t h
  · intro D m h
    rw [num_rot] at h
    exact e.full D m h
  · intro D m
    rw [num_rot]; exact e.rank D m

theorem Shape.eq (e : Shape A [x,y,z] H d) (m : W ∈ H) (n : V ∈ H)
    (a : ∀ t ∈ A, W t ↔ V t) (b : W x ↔ V x) (c : W y ↔ V y) (h : W z ↔ V z) :
    W = V := by
  have sub : ∀ t, retain A [x,y,z] t → (W t ↔ V t) := by
    intro t w
    rcases w with m|v
    · exact a t m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl <;> assumption
  exact incl_antisymm (fun t w => (sub _ (e.inside _ m t w)).mp w)
    (fun t v => (sub _ (e.inside _ n t v)).mpr v)

theorem Shape.max (e : Shape A X H d) (n : num A D = 6) : ∀ t ∈ A, D t :=
  of_max e.na (by rw [n,e.la]; omega)

theorem Shape.uncross (e : Shape A [x,y,z] H d) :
    Blocks A (select H (short A x y z)) := by
  refine ⟨e.na,e.la,e.nd.sublist List.filter_sublist,?_,
    fun _ m => (selected.mp m).2.2,?_⟩
  · intro W m V n
    obtain ⟨mw,⟨wx,wy,wz⟩,nw⟩ := selected.mp m
    obtain ⟨mv,⟨vx,vy,_⟩,_⟩ := selected.mp n
    exact selected.mpr ⟨e.meet _ mw _ mv,⟨⟨wx,vx⟩,⟨wy,vy⟩,fun a => wz a.1⟩,
      Nat.le_trans (num_mono e.na (fun _ _ h => h.1)) nw⟩
  · intro W m V n ne
    obtain ⟨mw,⟨wx,wy,wz⟩,nw⟩ := selected.mp m
    obtain ⟨mv,⟨vx,vy,vz⟩,nv⟩ := selected.mp n
    exact Nat.le_of_not_gt (fun g => ne (e.eq mw mv (e.overlap _ mw _ mv
      (by omega) (by omega) g) (by simp [wx,vx]) (by simp [wy,vy]) (by simp [wz,vz])))

theorem Shape.group (e : Shape A [x,y,z] H d) :
    mass H (H7SixCore.group A x y z) ≤ 13 := by
  unfold H7SixCore.group
  rw [filtered H (short A x y z) (fun W => 9 * (num A W : Int) - 17)]
  exact group_cap e.uncross

theorem Shape.one (e : Shape A [x,y,z] H d) :
    mass H (plusOne A x y z) ≤ unitI (oneOn A x y z H) := by
  apply one_bound e.nd (unit_range _).1
  · intro D m
    by_cases h : solo x y z D ∧ num A D = 6
    · have q : oneOn A x y z H := ⟨D,m,h⟩
      simp [plusOne,unitI,h,q]
    · simpa [plusOne,unitI,h] using (unit_range (oneOn A x y z H)).1
  · intro W m V n w v
    obtain ⟨⟨wx,wy,wz⟩,nw⟩ := unit_pos.mp w
    obtain ⟨⟨vx,vy,vz⟩,nv⟩ := unit_pos.mp v
    exact e.eq m n (fun t h => ⟨fun _ => e.max nv t h,fun _ => e.max nw t h⟩)
      (by simp [wx,vx]) (by simp [wy,vy]) (by simp [wz,vz])

theorem Shape.two (e : Shape A [x,y,z] H d) :
    mass H (plusTwo A x y z) ≤ unitI (twoOn A x y z H) := by
  apply one_bound e.nd (unit_range _).1
  · intro D m
    by_cases h : duo x y z D ∧ num A D = 6
    · have q : twoOn A x y z H := ⟨D,m,h⟩
      simp [plusTwo,unitI,h,q]
    · simpa [plusTwo,unitI,h] using (unit_range (twoOn A x y z H)).1
  · intro W m V n w v
    obtain ⟨⟨wx,wy,wz⟩,nw⟩ := unit_pos.mp w
    obtain ⟨⟨vx,vy,vz⟩,nv⟩ := unit_pos.mp v
    exact e.eq m n (fun t h => ⟨fun _ => e.max nv t h,fun _ => e.max nw t h⟩)
      (by simp [wx,vx]) (by simp [wy,vy]) (by simp [wz,vz])

theorem Shape.lane (e : Shape A [x,y,z] H d) :
    mass H (H7SixCore.lane A x y z) ≤
      13 + 17 * unitI (oneOn A x y z H) + 37 * unitI (twoOn A x y z H) := by
  unfold H7SixCore.lane
  rw [mass_add,mass_add,mass_times,mass_times]
  have := e.group
  have := e.one
  have := e.two
  omega

theorem Shape.cancel (e : Shape A [x,y,z] H d) (q : oneOn A x y z H) :
    mass H (H7SixCore.group A x y z) ≤ 10 * mass H (fun W => unitI (covers A x y z W)) := by
  obtain ⟨D,m,⟨dx,dy,dz⟩,d6⟩ := q
  have ex (W : Region α) (mw : W ∈ select H (gain A x y z)) :
      proj W D ∈ select H (covers A x y z) := by
    obtain ⟨w,⟨⟨wx,_,_⟩,n⟩,k⟩ := selected.mp mw
    have eq : num A (proj W D) = num A W :=
      num_eq (fun t h => ⟨And.left,fun a => ⟨a,e.max d6 t h⟩⟩)
    exact selected.mpr ⟨e.meet W w D m,⟨⟨wx,dx⟩,fun a => dy a.2,fun a => dz a.2⟩,
      by omega,by omega⟩
  have inj (W V T : Region α) (mw : W ∈ select H (gain A x y z))
      (mv : V ∈ select H (gain A x y z)) (p : proj W D = T) (q : proj V D = T) : W = V := by
    obtain ⟨w,⟨⟨wx,wy,wz⟩,_⟩,_⟩ := selected.mp mw
    obtain ⟨v,⟨⟨vx,vy,vz⟩,_⟩,_⟩ := selected.mp mv
    have eq := p.trans q.symm
    apply e.eq w v _ (by simp [wx,vx]) (by simp [wy,vy]) (by simp [wz,vz])
    intro t ht
    exact ⟨fun u => (show proj V D t from eq ▸ (show proj W D t from ⟨u,e.max d6 t ht⟩)).1,
      fun u => (show proj W D t from eq.symm ▸ (show proj V D t from ⟨u,e.max d6 t ht⟩)).1⟩
  have upper : mass H (H7SixCore.group A x y z) ≤ mass H (fun W => if gain A x y z W then 10 else 0) := by
    apply mass_le
    intro W _
    unfold H7SixCore.group gain
    by_cases h : short A x y z W
    · have := h.2
      simp only [h,ite_true,true_and]
      split <;> omega
    · simp [h]
  have num := charge (fun W T => proj W D = T) _ _ inj
    (e.nd.sublist List.filter_sublist) (fun W w => ⟨_,ex W w,rfl⟩)
  rw [tally] at upper
  unfold unitI
  rw [tally]
  omega

theorem Shape.port (e : Shape A [x,y,z] H d) :
    mass H (H7SixCore.port A x y z) ≤ 13 + 4 * unitI (oneOn A x y z H) := by
  unfold H7SixCore.port
  rw [mass_sub,mass_add,mass_times,mass_times]
  have q := e.one
  by_cases h : oneOn A x y z H
  · have := e.cancel h
    rw [show unitI (oneOn A x y z H) = 1 by simp [unitI,h]] at q ⊢
    omega
  · have := e.group
    have nn : 0 ≤ mass H (fun W => unitI (covers A x y z W)) :=
      mass_nn (fun _ _ => (unit_range _).1)
    rw [show unitI (oneOn A x y z H) = 0 by simp [unitI,h]] at q ⊢
    omega

theorem Shape.absent (_e : Shape A [x,y,z] H d) (h : ∀ W ∈ H, W z) :
    mass H (H7SixCore.port A x y z) ≤ 0 := by
  have eq : mass H (H7SixCore.port A x y z) = mass H (fun _ => 0) := by
    apply mass_eq
    intro W m
    simp [H7SixCore.port,H7SixCore.group,short,duo,plusOne,solo,unitI,covers,h _ m]
  rw [eq,mass_zero]; omega

theorem Shape.meet_one (e : Shape A [x,y,z] H d)
    (m : twoOn A x y z H) (n : twoOn A z x y H) : oneOn A x y z H := by
  obtain ⟨W,w,⟨wx,_,wz⟩,nw⟩ := m
  obtain ⟨V,v,⟨_,vx,vy⟩,nv⟩ := n
  exact ⟨_,e.meet W w V v,⟨⟨wx,vx⟩,fun h => vy h.2,fun h => wz h.1⟩,
    (num_all (W:=proj W V) (fun z h => ⟨e.max nw z h,e.max nv z h⟩)).trans e.la⟩

theorem Shape.pure_meet (e : Shape A [x,y,z] H d)
    (m : oneOn A x y z H) (n : oneOn A y z x H) :
    ∃ W ∈ H, num A W = 6 ∧ num [x,y,z] W = 0 := by
  obtain ⟨W,w,⟨_,wy,wz⟩,nw⟩ := m
  obtain ⟨V,v,⟨_,_,vx⟩,nv⟩ := n
  exact ⟨_,e.meet W w V v,(num_all (W:=proj W V)
    (fun t h => ⟨e.max nw t h,e.max nv t h⟩)).trans e.la,
    by simp [num_three,proj,wy,wz,vx]⟩

set_option pp.fullNames true
#print axioms Shape.lane
#print axioms Shape.port
#print axioms Shape.cancel
#print axioms Shape.pure_meet

end
end H7SixCore

