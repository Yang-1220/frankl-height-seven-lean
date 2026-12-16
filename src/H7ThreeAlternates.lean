import H7ThreeTight

/-! A retaining sender can either reserve an entire strict lower row
or obtain alternatives preserving every other sending generator.
No representative choices at another cover or target are used. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}


structure Reserve (F : Region α → Prop) (M E H : Region α) : Prop where
  parent : Cover F E M
  closed : F H
  below : Proper H E
  coreInside : Incl (core F M) H
  only : ∀ B, Cover F B M → Incl H B → B = E

theorem Reserve.units (v : Reserve F M E H) (s : System F) (hz : z ∈ gap S M E) :
    NoncoverUnit F M H z ∧ ∀ B, ¬ Recovery F M B H :=
  unique_cover_pays s.good s.cap v.parent v.closed v.below v.only v.coreInside
    (gapped.mp hz).2.1 (gapped.mp hz).2.2

theorem Reserve.unique (v : Reserve F M E H) (u : Reserve F M B H) : E = B :=
  (v.only _ u.parent u.below.1).symm

def FreeRow (F : Region α → Prop) (M E : Region α) : Prop :=
  ∃ H, Reserve F M E H

/-- Alternative cover for an unselected generator x. -/
structure Other (F : Region α → Prop) (M E B : Region α) (T : List α) (x : α) : Prop where
  lower : Cover F B M
  different : B ≠ E
  excludes : ¬ B x
  rest : ∀ y ∈ T, y ≠ x → B y

theorem TriplePlan.cut (q : TriplePlan F S g E r a b c) (hx : x ∈ [a,b,c]) :
    ∃ H, Cover F H E ∧ Incl (core F E) H ∧ ¬ H x ∧
      ∀ y ∈ [a,b,c], y ≠ x → H y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have f := q.payA.dir
    exact ⟨_,f.lower,f.kh,f.nc,by simp [f.ha,f.hb]⟩
  · have f := q.payB.dir
    exact ⟨_,f.lower,f.kh,f.nc,by simp [f.ha,f.hb]⟩
  · have f := q.payC.dir
    exact ⟨_,f.lower,f.kh,f.nc,by simp [f.ha,f.hb]⟩

theorem covered_step (s : System F) (c : Cover F H E) (ex : E x) (nx : ¬ H x) :
    step F H x = E := by
  apply Classical.byContradiction; intro no
  have st := step_closed s.good c.high c.lt.1 ex
  exact c.skip _ st ⟨step_incl F H x,fun e => nx (e.symm ▸ added F H x)⟩
    ⟨step_le c.high c.lt.1 ex,no⟩

theorem LinePlan.other (q : LinePlan F S g E a b c marks sends) (s : System F)
    (cv : Cover F E M) (keep : Incl (core F M) (core F E)) (no : ¬ FreeRow F M E)
    (sub : T ⊆ sends) (hx : x ∈ T) : ∃ B, Other F M E B T x := by
  obtain ⟨H,ch,k,nx,rest⟩ := q.basis.cut (q.send _ (sub hx)).1
  have sx := covered_step s ch (q.special (sub hx)).label nx
  apply Classical.byContradiction; intro none
  apply no
  refine ⟨H,cv,ch.low,ch.lt,incl_trans keep k,?_⟩
  intro B cb hb
  apply Classical.byContradiction; intro ne
  refine none ⟨B,cb,ne,?_,fun y hy yx => hb y (rest y (q.send y (sub hy)).1 yx)⟩
  intro bx
  have eb : Incl E B := sx ▸ step_le cb.low hb bx
  exact ne (Cover_eq_of_incl cv cb eb).symm

/-- An alternative cover supplies two witnesses missing from the chosen line. -/
structure OfferPair (F : Region α → Prop) (S : List α) (g : α → Region α)
    (M E B : Region α) (T : List α) (x : α) (W : List α) : Prop where
  source : Special F S g E x
  land : specialDest F g E x = M
  other : Other F M E B T x
  nd : W.Nodup
  len : W.length = 2
  valid : ∀ t ∈ W, t ∈ pick S (g x) ∧ ¬ B t

theorem LinePlan.offerPair (q : LinePlan F S g E a b c marks sends) (s : System F)
    (p : Selection F S) (lines : ChoiceLines F S g)
    (cv : Cover F E M) (keep : Incl (core F M) (core F E)) (no : ¬ FreeRow F M E)
    (sub : T ⊆ sends) (hx : x ∈ T) (land : specialDest F g E x = M) :
    ∃ B W, OfferPair F S g M E B T x W := by
  have u := q.special (sub hx)
  obtain ⟨B,b'⟩ := q.other s cv keep no sub hx
  obtain ⟨line,dx,t⟩ := lines x u.unselected
  obtain ⟨i,j,hi,hj,di,dj,ij⟩ := exterior_line s p b'.lower.low line dx b'.excludes t
  refine ⟨B,[i,j],u,land,b',by simp [ij],rfl,?_⟩
  intro z hz
  simp at hz
  rcases hz with rfl | rfl
  · exact ⟨picked.mpr ⟨(exterior.mp hi).1,di⟩,(exterior.mp hi).2⟩
  · exact ⟨picked.mpr ⟨(exterior.mp hj).1,dj⟩,(exterior.mp hj).2⟩

theorem OfferPair.shared (u : OfferPair F S g M E B T x W)
    (s : System F) (lines : ChoiceLines F S g) : W ⊆ pick S (Shared F M E) := by
  intro t ht
  obtain ⟨zt,nt⟩ := u.valid _ ht
  obtain ⟨ts,mt,et⟩ := gapped.mp (u.source.increments s lines u.land zt)
  exact picked.mpr ⟨ts,mt,et,B,u.other.lower,u.other.different,nt⟩

/-- If an alternative cover hits another sending generator but misses a
selected label of the latter's line, it misses that whole selected triple. -/
theorem OfferPair.cross (u : OfferPair F S g M E B T x W) (v : Special F S g E y)
    (s : System F) (lines : ChoiceLines F S g) (hy : y ∈ T) (yx : y ≠ x)
    (ht : z ∈ pick S (g y)) (nz : ¬ B z) : ∀ t ∈ pick S (g y), ¬ B t := by
  obtain ⟨l,dy,_⟩ := lines y v.unselected
  intro t h bt
  obtain ⟨ts,dt⟩ := picked.mp h
  have yt : y ≠ t := fun e => v.unselected (e.symm ▸ ts)
  have all := l.force s u.other.lower.low dy dt yt (u.other.rest y hy yx) bt
  exact nz (all z (picked.mp ht).2)

#check LinePlan.offerPair
#print axioms Reserve.units
#print axioms Reserve.unique
#print axioms TriplePlan.cut
#print axioms LinePlan.other
#print axioms LinePlan.offerPair
#print axioms OfferPair.cross
end
end H7Three
