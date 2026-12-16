import H7MaskSingle

/-! A rank bound for every supported retained trace, derived from
actual one-off witnesses of the four-terminal positive cubic. -/
namespace H7MaskGrowth
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer H7MaskSingle Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α} {B : Alphabet α}
variable {D A E U V W : Region α} {J : List α}

def tally : List α → Region α → Nat
  | [],_ => 0
  | x::J,D => bit D x + tally J D

def Peeling (F : Region α → Prop) : List α → Prop
  | [] => True
  | x::J => (∃ E, F E ∧ ¬ E x ∧ Incl (labels J) E) ∧ Peeling F J

theorem tally_agree (s : ∀ x ∈ J, U x ↔ V x) : tally J U = tally J V := by
  induction J with
  | nil => rfl
  | cons x J ih =>
    simp only [tally]
    rw [ih (fun y h => s y (by simp [h]))]
    have eq := s x (by simp)
    simp only [bit,eq]

theorem tally_le (J : List α) (i : Incl U V) : tally J U ≤ tally J V := by
  induction J with
  | nil => exact Nat.le_refl _
  | cons x J ih =>
    simp only [tally]
    apply Nat.add_le_add _ ih
    by_cases b : U x
    · rw [bit1 _ _ b,bit1 _ _ (i _ b)]
      exact Nat.le_refl _
    · rw [bit0 _ _ b]
      exact Nat.zero_le _

theorem peeling_depth (meet : InterClosed F) (p : Peeling F J) (d : F D) :
    Depth F D (tally J D) := by
  induction J generalizing D with
  | nil => exact Depth.base d
  | cons x J ih =>
    obtain ⟨⟨E,fe,off,on⟩,rest⟩ := p
    rw [tally]
    by_cases dx : D x
    · rw [bit1 _ _ dx,Nat.add_comm]
      have eq : tally J D = tally J (proj D E) := tally_agree (fun y hy =>
        ⟨fun a => ⟨a,on y hy⟩,And.left⟩)
      rw [eq]
      have ne : proj D E ≠ D := fun e => off (show proj D E x from e.symm ▸ dx).2
      exact Depth.next (ih rest (meet _ _ d fe)) d ⟨fun _ a => a.1,ne⟩
    · rw [bit0 _ _ dx,Nat.zero_add]
      exact ih rest d

def Cubic (F : Region α → Prop) (B : Alphabet α) :=
  ∃ s : Schedule α, Active F s (labels [B.p,B.a,B.x,B.y])
    (labels [B.a,B.x,B.y]) (labels [B.u,B.v,B.w])

def order (B : Alphabet α) := [B.p,B.u,B.v,B.w,B.y,B.x,B.a]

theorem cubic_peeling (cub : Cubic F B) (bot : F zero) (fa : F (sing F B.a))
    (tx : Terminal F B.x) (fe : F E) (ea : E B.a) (ex : E B.x) (ey : ¬ E B.y) :
    Peeling F (order B) := by
  obtain ⟨s,⟨g⟩⟩ := cub
  obtain ⟨T,ft,m,on⟩ := g.branches.allOn
  have nd := B.nd
  simp only [List.nodup_cons] at nd
  have pa : B.p ≠ B.a := fun eq => nd.1 (by simp [eq])
  have px : B.p ≠ B.x := fun eq => nd.1 (by simp [eq])
  have py : B.p ≠ B.y := fun eq => nd.1 (by simp [eq])
  have xa : B.x ≠ B.a := fun eq => nd.2.1 (by simp [eq])
  have uv : B.u ≠ B.v := fun eq => nd.2.2.2.2.1 (by simp [eq])
  have uw : B.u ≠ B.w := fun eq => nd.2.2.2.2.1 (by simp [eq])
  have vw : B.v ≠ B.w := fun eq => nd.2.2.2.2.2.1 (by simp [eq])
  have tp : ¬ T B.p := by
    intro z
    have h : proj (labels [B.p,B.a,B.x,B.y]) T B.p := ⟨by simp [labels],z⟩
    rw [m] at h
    simp [labels,pa,px,py] at h
  have flower : Incl (labels [B.a,B.x,B.y]) T := by rw [← m]; exact fun _ h => h.2
  have ta := flower B.a (by simp [labels])
  have tx' := flower B.x (by simp [labels])
  have ty := flower B.y (by simp [labels])
  obtain ⟨U,fu,lu,ou,ru⟩ := g.branches.off B.u (by simp)
  obtain ⟨V,fv,lv,ov,rv⟩ := g.branches.off B.v (by simp)
  obtain ⟨W,fw,lw,ow,_⟩ := g.branches.off B.w (by simp)
  have us := on B.u (by simp)
  have vs := on B.v (by simp)
  have ws := on B.w (by simp)
  have Uv := ru B.v (by simp) (Ne.symm uv)
  have Uw := ru B.w (by simp) (Ne.symm uw)
  have Vw := rv B.w (by simp) (Ne.symm vw)
  have na : ¬ sing F B.a B.x := fun h => xa (tx _ h)
  refine ⟨⟨T,ft,tp,?_⟩,⟨U,fu,ou,?_⟩,⟨V,fv,ov,?_⟩,⟨W,fw,ow,?_⟩,
          ⟨E,fe,ey,?_⟩,⟨sing F B.a,fa,na,extensive F _⟩,⟨zero,bot,(fun h => h),?_⟩,trivial⟩
  · simp [Incl,labels,us,vs,ws,ta,tx',ty]
  · intro z hz
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact Uv
    · exact Uw
    all_goals exact lu _ (by simp [labels])
  · intro z hz
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Vw
    all_goals exact lv _ (by simp [labels])
  · intro z hz
    apply lw
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hz with rfl|rfl|rfl <;> simp
  · simp [Incl,labels,ea,ex]
  · simp [Incl,labels]

theorem growth (meet : InterClosed F) (cub : Cubic F B) (bot : F zero)
    (fa : F (sing F B.a)) (tx : Terminal F B.x)
    (fe : F E) (ea : E B.a) (ex : E B.x) (ey : ¬ E B.y) :
    ∀ W, Incl W (retained B) → F (cl F W) →
    Depth F (cl F W) (H7Trace.width (mask B W)) := by
  intro W _ fw
  have peel := cubic_peeling cub bot fa tx fe ea ex ey
  have d := peeling_depth meet peel fw
  have le := tally_le (order B) (extensive F W)
  have e : H7Trace.width (mask B W) = tally (order B) W := by
    rw [width_mask]
    simp only [order,tally]
    omega
  rw [e]
  exact shorten d le

#print axioms cubic_peeling
#print axioms growth
end
end H7MaskGrowth
