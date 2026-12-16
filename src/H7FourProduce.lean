import H7FourShapes

/-! Strict lower bound for genuine positive indices, resolving both degree
and orientation without handling any outflow slot here. -/
namespace H7FourProduce
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskSingle H7MaskNormalize H7PetalKernel
open H7FourBase Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {Q : Quad α}
variable {D E U W V M : Region α} {H L K : List (Region α)} {P : List (Token α)}
variable {G J : List α} {x y z b : α} {r : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

theorem high_cases (sh : Shape F Q) (act : Active F s (S Q) W (labels J))
    (nd : J.Nodup) (many : 2 ≤ J.length) (e : 0 < earn (tag Q W)) :
    tag Q W = 14 ∧ W = flower Q ∧ ¬ W Q.p ∧ J.length ≤ 3 := by
  obtain ⟨st⟩ := act
  have fd := (st.branches.base sh.closed).1
  have a := extensive F W
  rcases four_cases Q W e with ⟨p,i,j⟩|⟨p,_,j,h,_⟩|⟨p,i,h⟩|⟨np,i,j,h,t⟩
  · have z := st.branches.rank sh.closed sh.cap nd
      (sh.fiveI _ fd (a _ p) (a _ j) (a _ i))
    omega
  · have z := st.branches.rank sh.closed sh.cap nd
      (sh.fiveH _ fd (a _ p) (a _ j) (a _ h))
    omega
  · exact (no_full sh ⟨st⟩ nd (by omega) p i h).elim
  · have z := st.branches.rank sh.closed sh.cap nd
      (climb sh.ih fd (pair_le fd (a _ i) (a _ h)))
    refine ⟨t,?_,np,by omega⟩
    apply incl_antisymm
    · intro v hv
      have w : v ∈ [Q.p,Q.i,Q.j,Q.h] := st.branches.leaves v hv
      exact (List.mem_cons.mp w).resolve_left (fun eq => np (eq ▸ hv))
    · intro v hv
      simp only [flower,labels,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> assumption

theorem high_limit (sh : Shape F Q) (ex : Exact4 F s Q (labels J) H)
    (nd : J.Nodup) (many : 2 ≤ J.length) : sum4 Q H ≤ 2 :=
  charge_one ex (fun _ m e => (high_cases sh ((ex.2.2 _).mp m) nd many e).1)

theorem least_high (f : Family F L) (sh : Shape F Q) (ex : Exact4 F s Q (labels J) H) :
    proj (S Q) (cl F (labels J)) ∈ H ∧ F (cl F (labels J)) ∧
      ∀ W ∈ H, Incl (proj (S Q) (cl F (labels J))) W := by
  obtain ⟨A,m⟩ := List.exists_mem_of_ne_nil H ex.2.1
  have l := (ex.2.2 A).mp m
  obtain ⟨V,_,small⟩ := least_trace sh.closed f.meets l
    (show Incl zero A from fun _ h => False.elim h)
  have eq : anchor F zero (labels J) = cl F (labels J) := by
    unfold anchor
    congr 1
    funext t; simp [zero]
  rw [eq] at V small
  obtain ⟨st⟩ := l
  obtain ⟨T,ft,_,on⟩ := st.branches.allOn
  exact ⟨(ex.2.2 _).mpr V,sh.closed _ ⟨T,ft,on⟩,fun _ hw =>
    small _ ((ex.2.2 _).mp hw) (fun _ h => False.elim h)⟩

theorem two_rank (sh : Shape F Q) (ex : Exact4 F s Q (labels [x,y]) H)
    (xy : x ≠ y) (fd : F (cl F (labels [x,y])))
    (m : proj (S Q) (cl F (labels [x,y])) ∈ H)
    (core : cl F (labels [x,y]) Q.j)
    (side : cl F (labels [x,y]) Q.i ∨ cl F (labels [x,y]) Q.h) :
    Depth F (cl F (labels [x,y])) 4 ∧
    ¬ (cl F (labels [x,y]) Q.i ∧ cl F (labels [x,y]) Q.h) := by
  let V := proj (S Q) (cl F (labels [x,y]))
  have act : Active F s (S Q) V (labels [x,y]) := (ex.2.2 _).mp m
  obtain ⟨st⟩ := act
  have fv := (st.branches.base sh.closed).1
  have inc : Incl V (cl F (labels [x,y])) := fun _ t => t.2
  have vj : V Q.j := ⟨by simp [S,labels],core⟩
  have ev := extensive F V
  constructor
  · have d2 : Depth F (cl F V) 2 := by
      rcases side with i|h
      · have vi : V Q.i := ⟨by simp [S,labels],i⟩
        exact climb sh.ij fv (pair_le fv (ev _ vj) (ev _ vi))
      · have vh : V Q.h := ⟨by simp [S,labels],h⟩
        exact climb sh.jh fv (pair_le fv (ev _ vj) (ev _ vh))
    obtain ⟨d4,sub⟩ := depth_grow sh.closed d2 fd ((cl_le_iff _ fd).mpr inc)
      (extensive F (labels [x,y])) st.branches.off.lift (by simp [xy])
    exact climb d4 fd sub
  · rintro ⟨i,h⟩
    have vi : V Q.i := ⟨by simp [S,labels],i⟩
    have vh : V Q.h := ⟨by simp [S,labels],h⟩
    have d3 := climb sh.ih fv (pair_le fv (ev _ vi) (ev _ vh))
    have r := pair_limit sh.closed sh.pc ⟨st⟩ xy inc d3
    omega

theorem high_positive (f : Family F L) (sh : Shape F Q) (ex : Exact4 F s Q (labels J) H)
    (nd : J.Nodup) (many : 2 ≤ J.length) (pos : 0 < sum4 Q H) :
    Positive F s Q (labels J) := by
  have any : ∃ W ∈ H, 0 < earn (tag Q W) := by
    apply Classical.byContradiction
    intro notAny
    exact Int.not_lt.mpr (no_positive ex (fun W w e => notAny ⟨W,w,e⟩)) pos
  obtain ⟨W,m,e⟩ := any
  obtain ⟨_,fl,np,le⟩ := high_cases sh ((ex.2.2 _).mp m) nd many e
  let V := proj (S Q) (cl F (labels J))
  obtain ⟨v,fd,least⟩ := least_high f sh ex
  have no : ¬ V Q.p := fun p => np (least W m _ p)
  have low : burn (tag Q V) < 2 := by
    have z := charge_low ex (fun A a h => (high_cases sh ((ex.2.2 _).mp a) nd many h).1) v
    change sum4 Q H ≤ 2 - (burn (tag Q V):Int) at z
    omega
  have req : V Q.j ∧ (V Q.i ∨ V Q.h) := by
    apply Classical.byContradiction
    intro bad
    have a (i : V Q.i) (j : V Q.j) : False := bad ⟨j,Or.inl i⟩
    have b (i : V Q.i) (h : V Q.h) : False :=
      bad ⟨⟨by simp [S,labels],sh.triangle _ fd i.2 h.2⟩,Or.inl i⟩
    have c (j : V Q.j) (h : V Q.h) : False := bad ⟨j,Or.inr h⟩
    exact Nat.not_le_of_lt low (low_tag Q V no a b c)
  have core : cl F (labels J) Q.j := req.1.2
  have side : cl F (labels J) Q.i ∨ cl F (labels J) Q.h := req.2.imp (fun h => h.2) (fun h => h.2)
  refine ⟨fl ▸ (ex.2.2 _).mp m,fun p => no ⟨by simp [S,labels],p⟩,req.1.2,side,?_⟩
  match J with
  | [x,y] =>
    have xy : x ≠ y := by simpa using nd
    exact Or.inl ⟨x,y,xy,rfl,two_rank sh ex xy fd v core side⟩
  | [x,y,z] => exact Or.inr ⟨x,y,z,nd,rfl⟩
  | [] | [_] => simp at many
  | _::_::_::_::_ => simp at le

def good (Q : Quad α) (P : List (Token α)) (K : List (Region α)) :=
  K.filter fun U => decide (0 < sum4 Q (layer P U))
def bad (Q : Quad α) (P : List (Token α)) (K : List (Region α)) :=
  K.filter fun U => decide (sum4 Q (layer P U) ≤ -2)

theorem balance (cap : ∀ U ∈ K, sum4 Q (layer P U) ≤ 2) :
    layered (price (coins4 Q)) P K ≤
      2 * ((good Q P K).length:Int) - 2 * ((bad Q P K).length:Int) := by
  induction K with
  | nil => simp [layered,good,bad]
  | cons U K ih =>
    have h := cap U (by simp)
    have rest := ih (fun V m => cap _ (List.mem_cons_of_mem _ m))
    rw [show layered (price (coins4 Q)) P (U::K) =
        sum4 Q (layer P U) + layered (price (coins4 Q)) P K by simp [sum4,layered]]
    have a : (good Q P (U::K)).length =
        (good Q P K).length + (if 0 < sum4 Q (layer P U) then 1 else 0) := by
      by_cases c : 0 < sum4 Q (layer P U) <;> simp [good,c]
    have b : (bad Q P (U::K)).length =
        (bad Q P K).length + (if sum4 Q (layer P U) ≤ -2 then 1 else 0) := by
      by_cases c : sum4 Q (layer P U) ≤ -2 <;> simp [bad,c]
    rw [a,b]
    split <;> split <;> omega

theorem outside_size (Q : Quad α) (ng : G.Nodup) :
    G.length ≤ (G.filter (fun x => decide (¬ S Q x))).length + 4 := by
  have cnt : ∀ T : List α,
      T.length = (T.filter (fun x => decide (¬ S Q x))).length +
        (T.filter (fun x => decide (S Q x))).length := by
    intro T
    induction T with
    | nil => rfl
    | cons x T ih =>
      by_cases h : S Q x <;> simp [h] at ih ⊢ <;> omega
  have nd : (G.filter (fun x => decide (S Q x))).Nodup := ng.sublist List.filter_sublist
  have inc : (G.filter (fun x => decide (S Q x))) ⊆ [Q.p,Q.i,Q.j,Q.h] := by
    intro x m
    exact (show S Q x from of_decide_eq_true (List.mem_filter.mp m).2)
  have le := nd.length_le_of_subset inc
  have e := cnt G
  simp only [List.length_cons,List.length_nil] at le
  omega

theorem singles_distinct (nd : G.Nodup) :
    (zero :: G.map (fun x => labels [x])).Nodup := by
  have inj {x y : α} (eq : labels [x] = labels [y]) : x = y := by
    have mem : labels [y] x := eq ▸ (show labels [x] x by simp [labels])
    simpa [labels] using mem
  have h : (G.map (fun x => labels [x])).Nodup := by
    induction G with
    | nil => simp
    | cons x G ih =>
      obtain ⟨nx,nd'⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_,ih nd'⟩
      intro hit
      obtain ⟨y,m,e⟩ := List.mem_map.mp hit
      exact nx (inj e ▸ m)
  refine List.nodup_cons.mpr ⟨?_,h⟩
  intro hit
  obtain ⟨y,_,eq⟩ := List.mem_map.mp hit
  exact (show zero y from eq ▸ (show labels [y] y by simp [labels]))

theorem many_bad (Q : Quad α) (P : List (Token α)) (K : List (Region α))
    (ng : G.Nodup) (z : zero ∈ bad Q P K)
    (singles : ∀ x, ¬ S Q x → labels [x] ∈ bad Q P K) :
    G.length ≤ (bad Q P K).length + 3 := by
  let A := G.filter fun x => decide (¬ S Q x)
  have nd : A.Nodup := ng.sublist List.filter_sublist
  have inc : zero :: A.map (fun x => labels [x]) ⊆ bad Q P K := by
    intro u m
    rcases List.mem_cons.mp m with eq|h
    · exact eq.symm ▸ z
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact singles x (of_decide_eq_true (List.mem_filter.mp hx).2)
  have h := (singles_distinct nd).length_le_of_subset inc
  rw [List.length_cons,List.length_map] at h
  have n : G.length ≤ A.length + 4 := outside_size Q ng
  omega

theorem produce (Q : Quad α) (f : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (ng : G.Nodup) (all : ∀ x, x ∈ G)
    (terms : ∀ x, S Q x → Terminal F x)
    (fm : F M) (depth : Depth F (pair F Q.p Q.j) 4)
    (mn : Minimum F (pair F Q.p Q.j) M [Q.i,Q.h]) (core : pair F Q.i Q.h Q.j) :
    ∃ (s : Schedule α) (K : List (Region α)), First F s (S Q) ∧ K.Nodup ∧
      G.length ≤ K.length + 3 ∧ ∀ U ∈ K, Positive F s Q U := by
  have sh := shape Q f bot cap terms fm depth mn core
  obtain ⟨s,P,K,first,nk,z,keys,groups,rev⟩ := ordered_table Q f bot all
  have neg := zero_loss (groups _ z) f bot terms (fun D fd _ i h => sh.triangle D fd i h)
  have bz : zero ∈ bad Q P K := List.mem_filter.mpr ⟨z,decide_eq_true neg⟩
  have sing (x : α) (t : labels [x] ∈ K) : sum4 Q (layer P (labels [x])) ≤ -2 :=
    single_loss f sh (groups _ t) (empty_singleton (groups _ t) f bot stars first terms)
  have singleBad (x : α) (outside : ¬ S Q x) : labels [x] ∈ bad Q P K := by
    have ix : labels [x] ∈ K := (keys _).mpr
      ⟨zero,terminal_single first bot (f.singles x) terms outside stars⟩
    exact List.mem_filter.mpr ⟨ix,decide_eq_true (sing x ix)⟩
  have lower := many_bad Q P K ng bz singleBad
  have allCaps : ∀ U ∈ K, sum4 Q (layer P U) ≤ 2 ∧
      (0 < sum4 Q (layer P U) → Positive F s Q U) := by
    intro U m
    have ex := groups _ m
    obtain ⟨J,nd,rfl⟩ := H7MaskAssembly.enumerate ng all U
    match J with
    | [] =>
      rw [show labels ([] : List α) = zero by funext a; simp [labels,zero]]
      exact ⟨by omega,fun p => False.elim (by omega)⟩
    | [x] =>
      have n := sing x m
      exact ⟨by omega,fun p => False.elim (by omega)⟩
    | x::y::J =>
      exact ⟨high_limit sh ex nd (by simp),high_positive f sh ex nd (by simp)⟩
  have bal := balance (fun U u => (allCaps U u).1)
  have nd : (good Q P K).Nodup := nk.sublist List.filter_sublist
  refine ⟨s,_,first,nd,by omega,?_⟩
  intro U h
  obtain ⟨m,p⟩ := List.mem_filter.mp h
  exact (allCaps U m).2 (of_decide_eq_true p)

set_option pp.fullNames true
#print axioms high_positive
#print axioms balance
#print axioms many_bad
#print axioms produce
end
end H7FourProduce
