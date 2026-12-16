import H7MaskMap
import H7TraceZero

/-! Conversion of active layers into the local seven-mask interface.
The remaining closure-geometric hypotheses are explicit in Geometry. -/
namespace H7MaskLayer
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {B : Alphabet α}
variable {S U V W D A E M : Region α} {H : List (Region α)} {J : List α}
variable {r j k : Nat} {one : Bool}

theorem project_mask (B : Alphabet α) (W : Region α) :
    mask B (proj (retained B) W) = mask B W := by
  apply (encode_agree _).mpr
  intro x hx
  exact ⟨And.right,fun h => ⟨hx,h⟩⟩

theorem subset_mask (B : Alphabet α) (sub : Incl V W) :
    H7Trace.sub (mask B V) (mask B W) = true := by
  rw [← project_mask B V,sub_iff B (fun _ h => h.1)]
  exact fun x h => sub x h.2

theorem no_side {a d e : Nat} (both : d &&& e = a) :
    d &&& (e ^^^ a) = 0 := by
  rw [← both]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and]
  cases d.testBit i <;> cases e.testBit i <;> simp

theorem side_ok (B : Alphabet α) (h : proj D E = A ∨ D = E) :
    H7Trace.sideOK (mask B A) (mask B E) (mask B D) = true := by
  rcases h with eq|eq
  · have m : mask B D &&& mask B E = mask B A := by rw [← mask_meet,eq]
    simp [H7Trace.sideOK,no_side m]
  · simp [H7Trace.sideOK,eq]

/-- This separate data consists of closed rows and actual ranks; there is
no assumed ordered-layer bound or local certificate. Traces of A,E_x,E_y
are given in the chosen 0,j,k coordinates on the last three letters. -/
structure Geometry (F : Region α → Prop) (B : Alphabet α) where
  meets : InterClosed F
  closed : ClosedWhenGood F
  cap : Cap F 6
  pairs : PairCap F 4
  arow : Region α
  xrow : Region α
  yrow : Region α
  j : Nat
  k : Nat
  jlt : j < 5
  klt : k < 5
  am : mask B arow = H7Trace.aMask j k
  xm : mask B xrow = H7Trace.xMask j k
  ym : mask B yrow = H7Trace.yMask j k
  source : arow = pair F B.p B.a
  sourceDepth : Depth F arow 4
  extendX : Proper arow xrow
  extendY : Proper arow yrow
  depthX : Depth F xrow 5
  depthY : Depth F yrow 5
  maxX : ¬ Depth F xrow 6
  maxY : ¬ Depth F yrow 6
  flower : ∀ D, F D → D B.x → D B.y → D B.a
  forced : ∀ D, F D → D B.u → D B.v → D B.w → D B.a ∧ D B.x
  growth : ∀ W, Incl W (retained B) → F (cl F W) →
    Depth F (cl F W) (H7Trace.width (mask B W))

theorem face (meets : InterClosed F) (fd : F D) (ad : Incl A D)
    (da : Depth F A 4) (de : Depth F E 5) (maxE : ¬ Depth F E 6)
    (ae : Incl A E) (maxD : ¬ Depth F D 6) :
    proj D E = A ∨ D = E := by
  by_cases z : proj D E = A
  · exact Or.inl z
  · have fm : F (proj D E) := meets _ _ fd (depth_closed _ de)
    have d5 : Depth F (proj D E) 5 :=
      Depth.next da fm ⟨fun x h => ⟨ad x h,ae x h⟩,Ne.symm z⟩
    have eq : proj D E = E := Classical.byContradiction (fun ne =>
      maxE (Depth.next d5 (depth_closed _ de) ⟨fun _ h => h.2,ne⟩))
    exact Or.inr (Classical.byContradiction (fun ne =>
      maxD (Depth.next de fd ⟨fun x h => (show proj D E x from eq.symm ▸ h).1,Ne.symm ne⟩)))

theorem geometric (g : Geometry F B) (nd : J.Nodup)
    (len : J.length = if one then 1 else 2)
    (h : Active F s (retained B) W (labels J)) :
    H7Trace.geo one g.j g.k (mask B W) = true := by
  obtain ⟨st⟩ := h
  have br := st.branches
  obtain ⟨fd,eq⟩ := br.base g.closed
  have sub := br.leaves
  have trace : mask B (cl F W) = mask B W := by rw [← project_mask B (cl F W),eq]
  have w : H7Trace.width (mask B W) + J.length ≤ 6 :=
    br.rank g.closed g.cap nd (g.growth W sub fd)
  have d6 : ¬ Depth F (cl F W) 6 := by
    intro d
    have bad := br.rank g.closed g.cap nd d
    cases one <;> simp at len <;> omega
  have size : (if one then decide (H7Trace.width (mask B W) ≤ 5)
         else decide (H7Trace.width (mask B W) ≤ 4)) = true := by
    cases one <;> simp at len ⊢ <;> omega
  have fl : (!(H7Trace.sub 12 (mask B W)) || H7Trace.sub 2 (mask B W)) = true := by
    rw [← trace]
    by_cases f : H7Trace.sub 12 (mask B (cl F W)) = true
    · obtain ⟨x,y⟩ := (sub12 B _).mp f
      have a := (sub2 B _).mpr (g.flower _ fd x y)
      simp [a]
    · simp [f]
  have fo : (!(H7Trace.sub 112 (mask B W)) || H7Trace.sub 6 (mask B W)) = true := by
    rw [← trace]
    by_cases f : H7Trace.sub 112 (mask B (cl F W)) = true
    · obtain ⟨u,v,z⟩ := (sub112 B _).mp f
      have a := (sub6 B _).mpr (g.forced _ fd u v z)
      simp [a]
    · simp [f]
  simp only [H7Trace.geo,size,fl,fo,Bool.true_and]
  rw [← trace]
  by_cases e : H7Trace.sub 3 (mask B (cl F W)) = true
  · obtain ⟨p,a⟩ := (sub3 B _).mp e
    have ad : Incl g.arow (cl F W) := by rw [g.source]; exact pair_le fd p a
    have sX := side_ok B (face g.meets fd ad g.sourceDepth g.depthX g.maxX g.extendX.1 d6)
    have sY := side_ok B (face g.meets fd ad g.sourceDepth g.depthY g.maxY g.extendY.1 d6)
    have aD := subset_mask B ad
    rw [g.am] at aD
    rw [g.am,g.xm] at sX
    rw [g.am,g.ym] at sY
    have casesD : (one || mask B (cl F W) == H7Trace.aMask g.j g.k) = true := by
      cases one
      · have ea : g.arow = cl F W := by
          apply Classical.byContradiction
          intro ne
          have unfair := br.rank g.closed g.cap nd (Depth.next g.sourceDepth fd ⟨ad,ne⟩)
          simp at len
          omega
        simp [← ea,g.am]
      · simp
    simp only [aD,casesD,sX,sY,Bool.and_self,Bool.or_true]
  · simp [e]

variable {h b c : α}

def Exact (F : Region α → Prop) (s : Schedule α) (B : Alphabet α)
    (U : Region α) (H : List (Region α)) :=
  H.Nodup ∧ H ≠ [] ∧ ∀ W, W ∈ H ↔ Active F s (retained B) W U

theorem minimum_row (g : Geometry F B)
    (ex : Exact F s B U H) :
    ∃ W ∈ H, W = proj (retained B) (cl F U) ∧ ∀ V ∈ H, Incl W V := by
  obtain ⟨V,hv⟩ := List.exists_mem_of_ne_nil H ex.2.1
  have h := (ex.2.2 _).mp hv
  have z : Incl zero V := fun _ t => False.elim t
  obtain ⟨act,_,least⟩ := least_trace g.closed g.meets h z
  have eq : anchor F zero U = cl F U := by
    unfold anchor
    have e : (fun x => zero x ∨ U x) = U := funext (fun x =>
      propext ⟨fun q => q.elim False.elim id,Or.inr⟩)
    rw [e]
  exact ⟨_,(ex.2.2 _).mpr act,congrArg (proj _) eq,
    fun _ m => least _ ((ex.2.2 _).mp m) (fun _ t => False.elim t)⟩

theorem local_base (g : Geometry F B)
    (ex : Exact F s B (labels J) H) (nd : J.Nodup)
    (len : J.length = if one then 1 else 2)
    (mem : W ∈ H) (least : ∀ V ∈ H, Incl W V) :
    H7Trace.Base one g.j g.k (mask B W) (masks B H) := by
  have small := fun V m => supported B ((ex.2.2 V).mp m)
  refine ⟨g.jlt,g.klt,inject_masks B ex.1 small,meet_masks B g.meets ex.2.2,
    List.mem_map_of_mem mem,?_⟩
  intro t th
  obtain ⟨V,m,rfl⟩ := List.mem_map.mp th
  exact ⟨mask_lt B V,(sub_iff B (small _ mem)).mpr (least V m),
    geometric g nd len ((ex.2.2 _).mp m)⟩

theorem pair_bound (g : Geometry F B)
    (live : Active F s (retained B) W (labels J)) (nd : J.Nodup)
    (ne : b ≠ h) (fd : F (pair F b h))
    (inW : Incl W (pair F b h)) (inJ : ∀ x ∈ J, pair F b h x)
    (d : Depth F (cl F W) r) : r + J.length ≤ 4 := by
  obtain ⟨st⟩ := live
  obtain ⟨dp,hp⟩ := depth_grow g.closed d fd ((cl_le_iff _ fd).mpr inW)
    inJ st.branches.off.lift nd
  by_cases e : grow F (cl F W) J = pair F b h
  · rw [e] at dp
    exact g.pairs b h ne fd _ dp
  · have := g.pairs b h ne fd _ (Depth.next dp fd ⟨hp,e⟩)
    omega

theorem non_pa (g : Geometry F B)
    (live : Active F s (retained B) W (labels J)) (_nd : J.Nodup)
    (pos : 0 < J.length)
    (small : ∀ r, Depth F (cl F W) r → r + J.length ≤ 4) :
    H7Trace.sub 3 (mask B W) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,a⟩ := (sub3 B W).mp yes
  obtain ⟨st⟩ := live
  have fd := (st.branches.base g.closed).1
  have ad : Incl g.arow (cl F W) := by
    rw [g.source]
    exact pair_le fd (extensive F _ _ p) (extensive F _ _ a)
  by_cases e : g.arow = cl F W
  · have d := g.sourceDepth
    rw [e] at d
    have := small _ d
    omega
  · have := small _ (Depth.next g.sourceDepth fd ⟨ad,e⟩)
    omega

theorem double_layer (g : Geometry F B)
    (ex : Exact F s B (labels [b,h]) H) (ne : b ≠ h) :
    total (price (coins B)) H ≤ 0 := by
  obtain ⟨W,m,eq,least⟩ := minimum_row g ex
  have live := (ex.2.2 _).mp m
  have nd : [b,h].Nodup := by simp [ne]
  have o := local_base (one:=false) g ex nd rfl m least
  have small : ∀ r, Depth F (cl F W) r → r + [b,h].length ≤ 4 := by
    intro r d
    obtain ⟨st⟩ := live
    obtain ⟨T,ft,_,on⟩ := st.branches.allOn
    have fd := pair_closed g.closed ft (on b (by simp)) (on h (by simp))
    have incl : Incl W (pair F b h) := by rw [eq]; exact fun _ z => z.2
    exact pair_bound g ⟨st⟩ nd ne fd incl (extensive F _) d
  have pa := non_pa g live nd (by simp) small
  have sw : H7Trace.width (mask B W) ≤ 2 := by
    obtain ⟨st⟩ := live
    have bound := small _ (g.growth W st.branches.leaves (st.branches.base g.closed).1)
    simp at bound
    exact bound
  have p3 : mask B W ≠ 3 := by intro f; rw [f] at pa; contradiction
  have p12 : mask B W ≠ 12 := by
    intro f
    have yes := (o.rows _ o.minimum).2.2
    rw [f] at yes
    simp only [H7Trace.geo,Bool.and_eq_true] at yes
    have bad : (!(H7Trace.sub 12 12) || H7Trace.sub 2 12) = true := yes.1.1.2
    contradiction
  have localScore := H7Trace.double_bound o sw p3 p12
  rw [lifted_score]
  omega

theorem high_layer (g : Geometry F B) (ex : Exact F s B (labels J) H)
    (nd : J.Nodup) (many : 3 ≤ J.length) :
    total (price (coins B)) H ≤ 0 := by
  have all : ∀ t, t ∈ masks B H → t < 128 ∧ H7Trace.width t ≤ 3 := by
    intro t m
    obtain ⟨W,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨st⟩ := (ex.2.2 W).mp mem
    have d := g.growth W st.branches.leaves (st.branches.base g.closed).1
    have r := st.branches.rank g.closed g.cap nd d
    exact ⟨mask_lt B W,by omega⟩
  have localScore := H7Trace.high_bound all
  rw [lifted_score]
  omega

#print axioms geometric
#print axioms minimum_row
#print axioms local_base
#print axioms double_layer
#print axioms high_layer
end
end H7MaskLayer

