import H7MaskLayer

/-! Actual single layers: derive the least masks from closure, and the two
exceptional singleton conclusions from the explicit exterior hypothesis. -/
namespace H7MaskSingle
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {B : Alphabet α}
variable {S U V W D : Region α} {H : List (Region α)} {h b c : α}

def PetalEscape (F : Region α → Prop) (B : Alphabet α) :=
  ∀ i j, ((i=B.x ∧ j=B.y) ∨ (i=B.y ∧ j=B.x)) → ∀ h,
    ¬ pair F B.x B.y h → Incl (pair F B.x B.y) (pair F i h) →
    ¬ pair F j h B.a

def Roots (F : Region α → Prop) (B : Alphabet α) :=
  Terminal F B.p ∧ Terminal F B.a ∧ Terminal F B.x ∧ Terminal F B.y ∧
  (∀ h r t, r ≠ h → t ≠ h → sing F h r → sing F h t → r=t)

theorem letter (B : Alphabet α) (i : Nat) (hi : i ∈ H7Trace.letters) :
    ∃ b, (∀ W, H7Trace.sub i (mask B W) = true ↔ W b) ∧
      (i=4 → b=B.x) ∧ (i=8 → b=B.y) := by
  simp only [H7Trace.letters,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨B.p,sub1 B,by simp⟩
  · exact ⟨B.a,sub2 B,by simp⟩
  · exact ⟨B.x,sub4 B,by simp⟩
  · exact ⟨B.y,sub8 B,by simp⟩
  · exact ⟨B.u,sub16 B,by simp⟩
  · exact ⟨B.v,sub32 B,by simp⟩
  · exact ⟨B.w,sub64 B,by simp⟩

theorem least_letter (g : Geometry F B) (ex : Exact F s B (labels [h]) H)
    (m : W ∈ H) (wb : W b) :
    ∃ T ∈ H, T b ∧ T = proj (retained B) (pair F b h) ∧
      (∀ Y ∈ H, Y b → Incl T Y) ∧ H7Trace.width (mask B T) ≤ 3 ∧
      H7Trace.sub 3 (mask B T) = false := by
  have live := (ex.2.2 _).mp m
  have z : Incl (labels [b]) W := by
    intro x hx
    have e : x=b := by simpa [labels] using hx
    exact e.symm ▸ wb
  obtain ⟨act,inc,least⟩ := least_trace g.closed g.meets live z
  have eq : anchor F (labels [b]) (labels [h]) = pair F b h := by
    unfold anchor pair
    have q : (fun x => labels [b] x ∨ labels [h] x) = labels [b,h] := by
      funext x
      simp [labels]
    rw [q]
  rw [eq] at act inc least
  let T := proj (retained B) (pair F b h)
  have tb := inc b (by simp [labels])
  have nd : [h].Nodup := by simp
  have small : ∀ r, Depth F (cl F T) r → r+[h].length ≤ 4 := by
    intro r d
    obtain ⟨st⟩ := live
    have fb := st.contains ones b wb
    have fh := (st.bit ones h (by simp [labels])).mpr trivial
    have ne : b ≠ h := by
      obtain ⟨E,_,we,no,_⟩ := st.branches.off h (by simp)
      exact fun e => no (e ▸ we b wb)
    exact pair_bound g act nd ne (pair_closed g.closed (st.real ones) fb fh)
      (fun _ t => t.2) (by
        intro x hx
        have e : x=h := by simpa using hx
        exact e.symm ▸ right F b h) d
  refine ⟨T,(ex.2.2 _).mpr act,tb,rfl,?_,?_,non_pa g act nd (by simp) small⟩
  · intro Y my yb
    apply least Y ((ex.2.2 _).mp my)
    intro i hi
    have e : i=b := by simpa [labels] using hi
    exact e.symm ▸ yb
  · obtain ⟨st⟩ := act
    have a := small _ (g.growth T st.branches.leaves (st.branches.base g.closed).1)
    simp at a
    exact a

theorem exceptional_mask {n : Nat} (lt : n<128) (s : H7Trace.sub n 14 = true)
    (a : H7Trace.sub 2 n = false) (f : H7Trace.sub 12 n = true → False)
    {i : Nat} (small : i=4 ∨ i=8) (si : H7Trace.sub i n = true) : n=i := by
  have ok : ((List.range 128).all fun k =>
    !(H7Trace.sub k 14) || H7Trace.sub 2 k || H7Trace.sub 12 k ||
      ((!H7Trace.sub 4 k || k==4) && (!H7Trace.sub 8 k || k==8))) = true := by decide +kernel
  have q := List.all_eq_true.mp ok n (List.mem_range.mpr lt)
  have no := Bool.eq_false_iff.mpr f
  rcases small with rfl|rfl
  · simp [s,a,no,si] at q; exact q.1
  · simp [s,a,no,si] at q; exact q.2

theorem singleton_side (g : Geometry F B) (esc : PetalEscape F B)
    (ex : Exact F s B (labels [h]) H)
    (sides : (b=B.x ∧ c=B.y) ∨ (b=B.y ∧ c=B.x))
    (m : W ∈ H) (eq : W = proj (retained B) (pair F b h))
    (r : mask B W = 14)
    {i : Nat} (small : i=4 ∨ i=8)
    (letterC : ∀ T, H7Trace.sub i (mask B T) = true ↔ T c) :
    i ∈ masks B H := by
  have xy : W B.x ∧ W B.y := (sub12 B W).mp (by rw [r]; decide)
  have wc : W c := by rcases sides with ⟨_,rfl⟩|⟨_,rfl⟩; exact xy.2; exact xy.1
  obtain ⟨Y,my,yc,eqY,least,_,_⟩ := least_letter g ex m wc
  obtain ⟨st⟩ := (ex.2.2 _).mp m
  have fh : ¬ pair F B.x B.y h := by
    obtain ⟨E,fe,we,no,_⟩ := st.branches.off h (by simp)
    exact fun ph => no (pair_le fe (we _ xy.1) (we _ xy.2) h ph)
  have big : Incl (pair F B.x B.y) (pair F b h) := by
    have fb : W b := by rcases sides with ⟨rfl,_⟩|⟨rfl,_⟩; exact xy.1; exact xy.2
    have closed := pair_closed g.closed (st.real ones) (st.contains ones b fb)
      ((st.bit ones h (by simp [labels])).mpr trivial)
    rw [eq] at xy
    exact pair_le closed xy.1.2 xy.2.2
  have na : ¬ Y B.a := by
    rw [eqY]
    exact fun q => esc b c sides h fh big q.2
  have sy := subset_mask B (least _ m wc)
  rw [r] at sy
  have f : H7Trace.sub 12 (mask B Y) = true → False := by
    intro yes
    obtain ⟨xx,yy⟩ := (sub12 B Y).mp yes
    obtain ⟨stY⟩ := (ex.2.2 _).mp my
    have a := g.flower _ (stY.real ones) (stY.contains ones _ xx) (stY.contains ones _ yy)
    have sa : retained B B.a := by simp [retained,labels,alphabet]
    exact na (stY.trace ones ▸ (show proj (retained B) (stY.run ones) B.a from ⟨sa,a⟩))
  have val := exceptional_mask (mask_lt B Y) sy
    (Bool.eq_false_iff.mpr (fun q => na ((sub2 B Y).mp q))) f small ((letterC Y).mpr yc)
  exact List.mem_map.mpr ⟨Y,my,val⟩

theorem witnesses (g : Geometry F B) (esc : PetalEscape F B)
    (ex : Exact F s B (labels [h]) H) : H7Trace.Witnesses (masks B H) := by
  intro i hi q hq iq
  obtain ⟨b,spec,bx,by'⟩ := letter B i hi
  obtain ⟨W,mem,rfl⟩ := List.mem_map.mp hq
  obtain ⟨T,mt,tb,e,least,sz,pa⟩ := least_letter g ex mem ((spec W).mp iq)
  refine ⟨mask B T,List.mem_map_of_mem mt,(spec T).mpr tb,sz,pa,?_,?_,?_⟩
  · intro z hz iz
    obtain ⟨Y,my,rfl⟩ := List.mem_map.mp hz
    exact subset_mask B (least _ my ((spec Y).mp iz))
  · intro eq r
    exact singleton_side g esc ex (Or.inl ⟨bx eq,rfl⟩) mt e r (Or.inr rfl) (sub8 B)
  · intro eq r
    exact singleton_side g esc ex (Or.inr ⟨by' eq,rfl⟩) mt e r (Or.inl rfl) (sub4 B)

theorem mask_nat (B : Alphabet α) (W : Region α) :
    mask B W = bit W B.p + 2*bit W B.a + 4*bit W B.x + 8*bit W B.y
      + 16*bit W B.u + 32*bit W B.v + 64*bit W B.w := by
  simp only [mask,alphabet,encode]
  omega

theorem bit0 (W : Region α) (x : α) (n : ¬W x) : bit W x = 0 := by
  simp [bit,n]
theorem bit1 (W : Region α) (x : α) (a : W x) : bit W x = 1 := (bitTrue W x).mpr a

theorem single_min (roots : Roots F B) (out : ¬ retained B h)
    (ex : Exact F s B (labels [h]) H) (m : W ∈ H)
    (e : W = proj (retained B) (sing F h)) (least : ∀ V ∈ H, Incl W V) :
    mask B W = 0 ∨
    (mask B W = 16 ∧ SingleMin F s (retained B) B.u h) ∨
    (mask B W = 32 ∧ SingleMin F s (retained B) B.v h) ∨
    (mask B W = 64 ∧ SingleMin F s (retained B) B.w h) := by
  have outside (b : α) (wb : W b) : b ≠ h := by
    rw [e] at wb
    exact fun eq => out (eq ▸ wb.1)
  have real (b : α) (wb : W b) : sing F h b := by rw [e] at wb; exact wb.2
  have no (i : α) (t : Terminal F i) : ¬ W i :=
    fun a => outside i a (t h (real i a))
  obtain ⟨tp,ta,tx,ty,unique⟩ := roots
  have red : mask B W = 16*bit W B.u + 32*bit W B.v + 64*bit W B.w := by
    rw [mask_nat,bit0 _ _ (no _ tp),bit0 _ _ (no _ ta),bit0 _ _ (no _ tx),bit0 _ _ (no _ ty)]
    omega
  have simple (b : α) (wb : W b) : SingleMin F s (retained B) b h := by
    have eq : W = labels [b] := by
      apply incl_antisymm
      · intro z wz
        have same := unique h z b (outside _ wz) (outside _ wb) (real _ wz) (real _ wb)
        simp [labels,same]
      · intro z zz
        have same : z=b := by simpa [labels] using zz
        exact same.symm ▸ wb
    constructor
    · have live := (ex.2.2 _).mp m
      rw [eq] at live
      exact live
    · exact fun Y y => least Y ((ex.2.2 _).mpr y) _ wb
  have off {b c : α} (bc : b ≠ c) (wb : W b) : ¬ W c :=
    fun wc => bc (unique h b c (outside _ wb) (outside _ wc) (real _ wb) (real _ wc))
  have tail := B.nd
  simp only [List.nodup_cons] at tail
  have uv : B.u ≠ B.v := fun eq => tail.2.2.2.2.1 (by simp [eq])
  have uw : B.u ≠ B.w := fun eq => tail.2.2.2.2.1 (by simp [eq])
  have vw : B.v ≠ B.w := fun eq => tail.2.2.2.2.2.1 (by simp [eq])
  by_cases wu : W B.u
  · exact Or.inr (Or.inl ⟨by rw [red,bit1 _ _ wu,bit0 _ _ (off uv wu),bit0 _ _ (off uw wu)],
      simple _ wu⟩)
  by_cases wv : W B.v
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [red,bit0 _ _ wu,bit1 _ _ wv,bit0 _ _ (off vw wv)],
      simple _ wv⟩))
  by_cases ww : W B.w
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [red,bit0 _ _ wu,bit0 _ _ wv,bit1 _ _ ww],
      simple _ ww⟩))
  · exact Or.inl (by rw [red,bit0 _ _ wu,bit0 _ _ wv,bit0 _ _ ww])

theorem bonus_pos (F : Region α → Prop) (s : Schedule α) (S : Region α) (b : α)
    (U : Region α) : 0 ≤ bonus F s S b U := by
  unfold bonus
  split <;> omega

theorem single_layer (g : Geometry F B) (esc : PetalEscape F B)
    (roots : Roots F B) (first : First F s (retained B))
    (ex : Exact F s B (labels [h]) H) :
    total (price (coins B)) H ≤
      lossBound F s (retained B) B.u B.v B.w (labels [h]) := by
  obtain ⟨W,m,eq,least⟩ := minimum_row g ex
  have live := (ex.2.2 _).mp m
  have nd : [h].Nodup := by simp
  have o := local_base (one:=true) g ex nd rfl m least
  obtain ⟨st⟩ := live
  have out := (first.1 h).mp (st.inside h (by simp [labels]))
  have casesW := single_min roots out ex m eq least
  have small : mask B W ∈ [0,16,32,64] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact casesW.imp_right (fun t => t.imp And.left (fun u => u.imp And.left And.left))
  have score := H7Trace.single_bound o small (witnesses g esc ex)
  have ne : labels [h] ≠ zero := by
    intro e
    have z : labels [h] h := by simp [labels]
    rw [e] at z
    exact z
  have hu := bonus_pos F s (retained B) B.u (labels [h])
  have hv := bonus_pos F s (retained B) B.v (labels [h])
  have hw := bonus_pos F s (retained B) B.w (labels [h])
  have pay {b : α} (z : SingleMin F s (retained B) b h) :
      bonus F s (retained B) b (labels [h]) = 8 :=
    ite_eq_left (show Marks F s (retained B) b (labels [h]) from ⟨h,rfl,z⟩)
  unfold lossBound
  rw [lifted_score,ite_eq_right ne]
  rcases casesW with eq|⟨eq,u⟩|⟨eq,v⟩|⟨eq,w⟩
  · simp [eq] at score
    omega
  · rw [pay u]
    simp [eq] at score
    omega
  · rw [pay v]
    simp [eq] at score
    omega
  · rw [pay w]
    simp [eq] at score
    omega

#print axioms witnesses
#print axioms single_min
#print axioms single_layer
end
end H7MaskSingle

