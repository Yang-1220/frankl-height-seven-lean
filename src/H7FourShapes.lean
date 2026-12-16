import H7FourBase
import H7PetalKernel

/-! Production of positive four-letter indices. On Q=(P,x,a,y), Q.j is
the core and Q.i,Q.h are the two petals. No choice of pair representatives,
placement of outflows or injection for doubles is assumed here. -/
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

def flower (Q : Quad α) := labels [Q.i,Q.j,Q.h]
structure Positive (F : Region α → Prop) (s : Schedule α) (Q : Quad α)
    (U : Region α) : Prop where
  live : Active F s (S Q) (flower Q) U
  nop : ¬ cl F U Q.p
  core : cl F U Q.j
  side : cl F U Q.i ∨ cl F U Q.h
  casesU : (∃ x y, x ≠ y ∧ U = labels [x,y] ∧ Depth F (cl F U) 4 ∧
      ¬ (cl F U Q.i ∧ cl F U Q.h)) ∨ (∃ x y z, [x,y,z].Nodup ∧ U = labels [x,y,z])

structure Shape (F : Region α → Prop) (Q : Quad α) : Prop where
  closed : ClosedWhenGood F
  cap : Cap F 6
  pc : PairCap F 4
  d4 : Depth F (pair F Q.p Q.j) 4
  six : ∀ D, F D → D Q.p → D Q.i → D Q.h → Depth F D 6
  fiveI : ∀ D, F D → D Q.p → D Q.j → D Q.i → Depth F D 5
  fiveH : ∀ D, F D → D Q.p → D Q.j → D Q.h → Depth F D 5
  triangle : ∀ D, F D → D Q.i → D Q.h → D Q.j
  ij : Depth F (pair F Q.j Q.i) 2
  jh : Depth F (pair F Q.j Q.h) 2
  ih : Depth F (pair F Q.i Q.h) 3

theorem shape (Q : Quad α) (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (terms : ∀ x, S Q x → Terminal F x)
    (fm : F M) (depth : Depth F (pair F Q.p Q.j) 4)
    (mn : Minimum F (pair F Q.p Q.j) M [Q.i,Q.h]) (core : pair F Q.i Q.h Q.j) :
    Shape F Q := by
  have hc := (counts f bot).good
  have pc := pair_cap f bot cap
  have sides := faces hc f.meets cap depth fm mn
  have nd := Q.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have t := terms Q.j (by simp [S,labels])
  have d3 := flower_depth f bot t (show Q.j ≠ Q.i by grind) (show Q.i ≠ Q.h by grind)
    core (depth_closed _ sides.dx) (sides.ax.1 _ (H7Exchange.right _ _ _)) sides.xx sides.xy
  have tri (D : Region α) (fd : F D) (di : D Q.i) (dh : D Q.h) : D Q.j :=
    pair_le fd di dh _ core
  refine ⟨hc,cap,pc,depth,?_,?_,?_,tri,petal_depth f bot t (by grind),
    petal_depth f bot t (by grind),d3⟩
  · intro D fd dp di dh
    have sI := step_le fd (pair_le fd dp (tri D fd di dh)) di
    exact Depth.next sides.dx fd ⟨sI,fun eq => sides.xy (eq.symm ▸ dh)⟩
  · intro D fd dp dj di
    exact climb sides.dx fd (step_le fd (pair_le fd dp dj) di)
  · intro D fd dp dj dh
    exact climb sides.dy fd (step_le fd (pair_le fd dp dj) dh)

theorem tagP (Q : Quad α) (W : Region α) : H7Trace.sub 1 (tag Q W) = true ↔ W Q.p := by
  change H7Trace.sub (2^0) _ = true ↔ _
  rw [pow_sub,tag,test_head,decide_eq_true_eq]

theorem tagJ (Q : Quad α) (W : Region α) : H7Trace.sub 4 (tag Q W) = true ↔ W Q.j := by
  change H7Trace.sub (2^2) _ = true ↔ _
  rw [pow_sub,tag]
  change (encode _ _).testBit (1+1) = true ↔ _
  rw [test_tail]
  change (encode _ _).testBit (0+1) = true ↔ _
  rw [test_tail,test_head,decide_eq_true_eq]

theorem tag_sub (Q : Quad α) (v : Incl V W) : H7Trace.sub (tag Q V) (tag Q W) = true := by
  have e : proj V W = V := incl_antisymm (fun _ h => h.1) (fun x h => ⟨h,v _ h⟩)
  rw [H7Trace.sub,beq_iff_eq,tag,tag,← encode_meet,e]

theorem no_full (sh : Shape F Q) (act : Active F s (S Q) W (labels J))
    (nd : J.Nodup) (nz : 0 < J.length) (p : W Q.p) (i : W Q.i) (h : W Q.h) : False := by
  obtain ⟨st⟩ := act
  have fd := (st.branches.base sh.closed).1
  have e := extensive F W
  have z := st.branches.rank sh.closed sh.cap nd
    (sh.six _ fd (e _ p) (e _ i) (e _ h))
  omega

theorem positive_single (sh : Shape F Q) (act : Active F s (S Q) W (labels [x]))
    (e : 0 < earn (tag Q W)) : tag Q W ∈ [7,13,14] := by
  have n := no_full sh act (by simp) (by simp)
  have t := positive_tag _ e
  have only : tag Q W ≠ 11 ∧ tag Q W ≠ 15 := by
    rw [tag_nat]
    by_cases p : W Q.p <;> by_cases i : W Q.i <;>
      by_cases j : W Q.j <;> by_cases h : W Q.h <;>
      simp [bit,p,i,j,h] <;> exact n p i h
  simp at t ⊢
  grind

theorem least_single (f : Family F L) (sh : Shape F Q)
    (ex : Exact4 F s Q (labels [x]) H) (m : W ∈ H) (wb : W b) :
    ∃ V ∈ H, V b ∧ (∀ R ∈ H, R b → Incl V R) ∧ ¬ (V Q.p ∧ V Q.j) := by
  have sub : Incl (labels [b]) W := by
    intro z hz
    have e : z = b := by simpa [labels] using hz
    exact e.symm ▸ wb
  obtain ⟨act,inc,least⟩ := least_trace sh.closed f.meets ((ex.2.2 _).mp m) sub
  have eq : anchor F (labels [b]) (labels [x]) = pair F b x := by
    unfold anchor pair
    congr 1
    funext t; simp [labels]
  rw [eq] at act inc least
  let V := proj (S Q) (pair F b x)
  have vb : V b := inc b (by simp [labels])
  refine ⟨V,(ex.2.2 _).mpr act,vb,?_,?_⟩
  · intro R mr rb
    apply least R ((ex.2.2 _).mp mr)
    intro z hz
    have e : z = b := by simpa [labels] using hz
    exact e.symm ▸ rb
  · rintro ⟨p,j⟩
    obtain ⟨st⟩ := act
    obtain ⟨N,fn,vn,nx,_⟩ := st.branches.off x (by simp)
    have ne : b ≠ x := fun e => nx (e ▸ vn _ vb)
    obtain ⟨T,ft,eqT,on⟩ := st.branches.allOn
    have tb : T b := (show proj (S Q) T b from eqT.symm ▸ vb).2
    have fv := pair_closed sh.closed ft tb (on x (by simp))
    have below := pair_le fv p.2 j.2
    have off : ¬ pair F Q.p Q.j x := fun bad =>
      nx (pair_le fn (vn _ p) (vn _ j) _ bad)
    have d5 := Depth.next sh.d4 fv ⟨below,fun e => off (e.symm ▸ H7Exchange.right _ _ _)⟩
    have r := sh.pc _ _ ne fv _ d5
    omega

theorem common_atom {t : Nat} (lt : t < 16) (sub : H7Trace.sub t 5 = true)
    (no : ¬ (H7Trace.sub 1 t = true ∧ H7Trace.sub 4 t = true)) :
    (H7Trace.sub 1 t = true → t = 1) ∧ (H7Trace.sub 4 t = true → t = 4) := by
  have chk : ((List.range 16).all fun t => !(H7Trace.sub t 5) ||
    (H7Trace.sub 1 t && H7Trace.sub 4 t) ||
    ((!(H7Trace.sub 1 t) || t == 1) && (!(H7Trace.sub 4 t) || t == 4))) = true := by decide +kernel
  have a := List.all_eq_true.mp chk _ (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,Bool.and_eq_true] at a
  grind

theorem single_atom {t : Nat} (lt : t < 16)
    (sub : H7Trace.sub t 7 = true ∨ H7Trace.sub t 13 = true)
    (p : H7Trace.sub 1 t = true) (j : ¬ H7Trace.sub 4 t = true) :
    t = 1 ∨ (t &&& 14) = 2 ∨ (t &&& 14) = 8 := by
  have chk : ((List.range 16).all fun t =>
    !(H7Trace.sub t 7 || H7Trace.sub t 13) || !(H7Trace.sub 1 t) ||
    H7Trace.sub 4 t || t == 1 || (t &&& 14) == 2 || (t &&& 14) == 8) = true := by decide +kernel
  have a := List.all_eq_true.mp chk _ (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true] at a
  grind

theorem tag_meet (f : Family F L) (ex : Exact4 F s Q U H)
    {a b : Nat} (u : a ∈ H.map (tag Q)) (v : b ∈ H.map (tag Q)) :
    (a &&& b) ∈ H.map (tag Q) := by
  obtain ⟨A,am,rfl⟩ := List.mem_map.mp u
  obtain ⟨B,bm,rfl⟩ := List.mem_map.mp v
  exact List.mem_map.mpr ⟨proj A B,(ex.2.2 _).mpr
    (active_meet f.meets ((ex.2.2 _).mp am) ((ex.2.2 _).mp bm)),encode_meet _ _ _⟩

theorem two_costs (f : Family F L) (sh : Shape F Q)
    (ex : Exact4 F s Q (labels [x]) H)
    (i : 7 ∈ H.map (tag Q)) (h : 13 ∈ H.map (tag Q)) :
    1 ∈ H.map (tag Q) ∧ 4 ∈ H.map (tag Q) := by
  have meet : 5 ∈ H.map (tag Q) := tag_meet f ex i h
  obtain ⟨W,w,w5⟩ := List.mem_map.mp meet
  have p := (tagP Q W).mp (by rw [w5]; decide)
  have j := (tagJ Q W).mp (by rw [w5]; decide)
  obtain ⟨A,a,ap,la,na⟩ := least_single f sh ex w p
  obtain ⟨B,b,bj,lb,nb⟩ := least_single f sh ex w j
  have sa := tag_sub Q (la W w p)
  have sb := tag_sub Q (lb W w j)
  rw [w5] at sa sb
  have e := (common_atom (tag_bound Q A) sa (by rw [tagP,tagJ]; exact na)).1
    ((tagP Q A).mpr ap)
  have d := (common_atom (tag_bound Q B) sb (by rw [tagP,tagJ]; exact nb)).2
    ((tagJ Q B).mpr bj)
  exact ⟨List.mem_map.mpr ⟨_,a,e⟩,List.mem_map.mpr ⟨_,b,d⟩⟩

theorem one_cost (f : Family F L) (sh : Shape F Q)
    (ex : Exact4 F s Q (labels [x]) H)
    (i : 7 ∈ H.map (tag Q) ∨ 13 ∈ H.map (tag Q)) (h : 14 ∈ H.map (tag Q)) :
    ∃ t ∈ H.map (tag Q), t = 1 ∨ t = 2 ∨ t = 8 := by
  have wh : ∃ W ∈ H, tag Q W = 7 ∨ tag Q W = 13 := by
    rcases i with a|a
    · obtain ⟨W,w,v⟩ := List.mem_map.mp a; exact ⟨W,w,Or.inl v⟩
    · obtain ⟨W,w,v⟩ := List.mem_map.mp a; exact ⟨W,w,Or.inr v⟩
  obtain ⟨W,w,t⟩ := wh
  have p := (tagP Q W).mp (by rcases t with a|a <;> rw [a] <;> decide)
  obtain ⟨A,a,ap,la,na⟩ := least_single f sh ex w p
  have sa := tag_sub Q (la W w p)
  have z := single_atom (tag_bound Q A)
    (by rcases t with b|b
        · rw [b] at sa; exact Or.inl sa
        · rw [b] at sa; exact Or.inr sa)
    ((tagP Q A).mpr ap) (fun j => na ⟨ap,(tagJ Q A).mp j⟩)
  have ma : tag Q A ∈ H.map (tag Q) := List.mem_map_of_mem a
  rcases z with e|e
  · exact ⟨_,ma,Or.inl e⟩
  · exact ⟨_,tag_meet f ex ma h,Or.inr e⟩

theorem single_loss (f : Family F L) (sh : Shape F Q)
    (ex : Exact4 F s Q (labels [x]) H) (z : zero ∈ H) : sum4 Q H ≤ -2 := by
  have zeroTag : 0 ∈ H.map (tag Q) := List.mem_map.mpr ⟨_,z,tag_zero Q⟩
  have pos : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [7,13,14] :=
    fun W m e => positive_single sh ((ex.2.2 W).mp m) e
  by_cases both : 7 ∈ H.map (tag Q) ∧ 13 ∈ H.map (tag Q)
  · obtain ⟨a,b⟩ := two_costs f sh ex both.1 both.2
    exact budget ex [7,13,14] [0,1,4] pos (by decide) (by
      intro n m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> assumption)
  have m0 : ∀ t ∈ [0], t ∈ H.map (tag Q) := fun _ a => (List.mem_singleton.mp a).symm ▸ zeroTag
  by_cases some : 7 ∈ H.map (tag Q) ∨ 13 ∈ H.map (tag Q)
  · have only (W : Region α) (m : W ∈ H) (e : 0 < earn (tag Q W)) :
        (tag Q W = 7 ∧ 7 ∈ H.map (tag Q)) ∨ (tag Q W = 13 ∧ 13 ∈ H.map (tag Q)) ∨
        (tag Q W = 14 ∧ 14 ∈ H.map (tag Q)) := by
      have a := pos W m e
      have b : tag Q W ∈ H.map (tag Q) := List.mem_map_of_mem m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      grind
    by_cases ff : 14 ∈ H.map (tag Q)
    · obtain ⟨t,mt,c⟩ := one_cost f sh ex some ff
      have nd : [0,t].Nodup := by rcases c with rfl|rfl|rfl <;> decide
      have req : ∀ u ∈ [0,t], u ∈ H.map (tag Q) := by
        intro u a; simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with rfl|rfl <;> assumption
      rcases some with a|a
      · have cover : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [7,14] := by
          intro W w e; have o := only W w e; simp; grind
        rcases c with rfl|rfl|rfl <;> exact budget ex [7,14] _ cover nd req
      · have cover : ∀ W ∈ H, 0 < earn (tag Q W) → tag Q W ∈ [13,14] := by
          intro W w e; have o := only W w e; simp; grind
        rcases c with rfl|rfl|rfl <;> exact budget ex [13,14] _ cover nd req
    · rcases some with a|a
      · exact budget ex [7] [0] (by intro W w e; have o := only W w e; simp; grind) (by decide) m0
      · exact budget ex [13] [0] (by intro W w e; have o := only W w e; simp; grind) (by decide) m0
  · exact Int.le_trans (charge_low ex (fun W w e => by
      have a := pos W w e
      have b : tag Q W ∈ H.map (tag Q) := List.mem_map_of_mem w
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      grind) z) (by rw [tag_zero]; decide)

set_option pp.fullNames true
#print axioms shape
#print axioms least_single
#print axioms single_loss
end
end H7FourProduce
