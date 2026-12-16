import H7LeafRanks
import H7ThreeLow

/-! Rank-four triangle exclusion over actual singleton rows. The rank of
an unsupported set is never assumed; Rank is a statement on all its
actual supersets, hence also valid for a set without such supersets. -/
namespace H7Triangle
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Branches H7Ordered
open H7OrderedBasis H7OrderedMargins H7Leaf Classical
noncomputable section
universe ℓ
variable {α : Type ℓ} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B M N : Region α}
variable {p a b c d e i j h k t u v w x y z : α} {r n : Nat}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


structure World (F : Region α → Prop) (L : List (Region α)) (G : List α)
    : Prop extends H7Leaf.System F L G where
  atom : ∀ x, F (labels [x])
  proper : ¬ F top

theorem sing_eq (at' : F (labels [x])) : sing F x = labels [x] :=
  incl_antisymm (contained at' (fun _ h => h)) (extensive F _)

theorem World.term (ctx : World F L G) (x : α) : Terminal F x := by
  intro y hy
  rw [sing_eq (ctx.atom y)] at hy
  simpa [labels] using hy

theorem World.terms (ctx : World F L G) (V : Region α) :
    ∀ x, V x → Terminal F x := fun x _ => ctx.term x

theorem World.out (ctx : World F L G) (fm : F M) : ∃ z, ¬ M z := by
  apply Classical.byContradiction
  intro neg
  have all : M=top := incl_antisymm (fun _ _ => trivial)
    (fun z _ => Classical.byContradiction fun no => neg ⟨z,no⟩)
  exact ctx.proper (all ▸ fm)

theorem make_world (rows : Rows L 6) (weak : H7Saturation.Weak L)
    (bottom : zero ∈ L) (atoms : ∀ x, labels [x] ∈ L)
    (pc : PairCap (real L) 3) (ng : G.Nodup) (all : ∀ x, x ∈ G) :
    World (real L) L G := by
  have se : ∀ x, sing (real L) x = labels [x] := fun x => sing_eq (atoms x)
  refine ⟨⟨⟨fun _ => Iff.rfl,rows.nodup,?_,?_,rows.meet⟩,bottom,?_,rows.height,pc,ng,all⟩,
    atoms,rows.proper⟩
  · intro x
    have := weak x
    have := off_add L x
    omega
  · intro x
    rw [se]
    exact atoms x
  · intro x y hit ne
    rw [se] at hit
    exact False.elim (ne (by simpa [labels] using hit))

def Rank (F : Region α → Prop) (I : List α) (r : Nat) :=
  ∀ T, F T → Incl (labels I) T → Depth F T r

theorem Rank.of_dep (d : Depth F (cl F (labels I)) r) : Rank F I r :=
  fun _ ft on => depth_mono d ft (contained ft on)

theorem Rank.dep (q : Rank F I r) (ctx : World F L G)
    (ft : F T) (sub : Incl (labels I) T) : Depth F (cl F (labels I)) r :=
  q _ (ctx.good _ ⟨_,ft,sub⟩) (extensive F _)

theorem Rank.mono (q : Rank F I r) (sub : Incl (labels I) (labels J)) : Rank F J r :=
  fun _ ft on => q _ ft (incl_trans sub on)

theorem Rank.shorter (q : Rank F I r) (h : n ≤ r) : Rank F I n :=
  fun _ ft on => shorten (q _ ft on) h

theorem Rank.except (q : Rank F I r) (ctx : World F L G)
    (sub : Incl (labels I) (labels J)) (jx : x ∈ J) (no : ¬ cl F (labels I) x) :
    Rank F J (r+1) := by
  intro T ft on
  have inc := incl_trans sub on
  exact rise (q.dep ctx ft inc) ft (contained ft inc) no (on _ jx)

theorem Rank.separate (q : Rank F I r) (ctx : World F L G)
    (sub : Incl (labels I) (labels J)) (jx : x ∈ J)
    (fm : F M) (im : Incl (labels I) M) (mx : ¬ M x) : Rank F J (r+1) :=
  q.except ctx sub jx (fun h => mx (contained fm im x h))

theorem Rank.bound (q : Rank F I r) (ctx : World F L G)
    (act : Active F s S (labels I) (labels J)) (nd : J.Nodup) : r + J.length ≤ 6 := by
  have fw := ((Classical.choice act).branches.base ctx.good).1
  exact active_bound ctx.toSystem nd act (fun _ h => h) (q _ fw (extensive F _))

theorem Rank.toggle (q : Rank F I r) (ctx : World F L G)
    {D E : List α} (act : Active F s S W (labels J))
    (sub : Incl (labels I) W) (js : ∀ x∈D, x∈J) (nd : D.Nodup)
    (ie : Incl (labels I) (labels E)) (de : Incl (labels D) (labels E)) :
    Rank F E (r+D.length) := by
  intro T ft on
  have tv := incl_trans ie on
  exact restrictDepth ctx.toSystem act js nd sub (q.dep ctx ft tv) ft tv (incl_trans de on)

theorem World.one (ctx : World F L G) (x : α) : Rank F [x] 1 :=
  Rank.of_dep (d_one ctx.toSystem x)

theorem World.two (ctx : World F L G) (ne : x ≠ y) : Rank F [x,y] 2 :=
  Rank.of_dep (termPair ctx.toSystem (ctx.term y) ne)

theorem World.pairNe (ctx : World F L G) (ne : x ≠ y)
    (rank : Rank F [x,y,z] 4) : ¬ pair F x y z := by
  intro hit
  have f := ctx.counts.pair ne
  have dep := rank _ f (by simp [Incl,labels,hit,left F x y,right F x y])
  have := ctx.pc x y ne f _ dep
  omega

theorem many_points (d : Depth F M n) : ∃ X : List α, X.Nodup ∧ X.length=n ∧ Incl (labels X) M := by
  induction d with
  | base => exact ⟨[],by simp,rfl,by simp [Incl,labels]⟩
  | next hd _ step ih =>
    obtain ⟨I,nd,len,sub⟩ := ih
    obtain ⟨x,mx,ax⟩ := outside step
    refine ⟨x::I,List.nodup_cons.mpr ⟨fun m => ax (sub _ m),nd⟩,by simp [len],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with e|m
    · exact e.symm ▸ mx
    · exact step.1 z (sub z m)

theorem extra (d : Depth F M n) (len : I.length<n) : ∃ x, M x ∧ x∉I := by
  obtain ⟨X,nd,lx,sub⟩ := many_points d
  apply Classical.byContradiction
  intro no
  have i : X ⊆ I := fun z m => Classical.byContradiction (fun n => no ⟨z,sub z m,n⟩)
  have := nd.length_le_of_subset i
  omega

theorem in_actual (act : Active F s S W (labels J)) :
    ∃ M, F M ∧ Incl W M ∧ (∀ z∈J, M z) ∧ ∀ x, S x → M x → W x := by
  obtain ⟨M,fm,e,on⟩ := (Classical.choice act).branches.allOn
  exact ⟨M,fm,by rw [←e]; exact fun _ h => h.2,on,
    fun x sx mx => e ▸ (show proj S M x from ⟨sx,mx⟩)⟩

theorem off_actual (act : Active F s S W (labels J)) (mem : x∈J) :
    ¬ cl F W x := (Classical.choice act).branches.off.lift.out mem

theorem bind_active (ctx : World F L G) (act : Active F s S W (labels [h]))
    (sub : Incl (labels I) W) (rank : Rank F I 3)
    (on : Incl (labels I) (pair F x h)) (xh : x ≠ h) : False := by
  have fw := ((Classical.choice act).branches.base ctx.good).1
  have dp := rank.dep ctx fw (incl_trans sub (extensive F _))
  have dep := depth_over ctx.toSystem (by simp : [h].Nodup) act sub dp
    (ctx.counts.pair xh) on (by simp [right F x h])
  have := ctx.pc _ _ xh (ctx.counts.pair xh) _ dep
  simp at this

theorem singleAt (ctx : World F L G) (act : Active F s S (labels [x,y]) (labels [h]))
    (rank : Rank F [x,y] 3) : Active F s S (labels [x]) (labels [h]) := by
  have wx : labels [x,y] x := by simp [labels]
  have no : ¬ pair F x h y := by
    intro hit
    exact bind_active ctx act (fun _ h => h) rank (by simp [Incl,labels,hit,left F x h])
      (fun e => off_actual act (by simp : h∈[h]) (e ▸ extensive F _ _ wx))
  have r := single_restrict ctx.toSystem act wx
  have eq : proj (labels [x,y]) (pair F x h) = labels [x] := by
    apply incl_antisymm _ (incl_one.mpr ⟨wx,left F x h⟩)
    intro z hz
    have zy : z ≠ y := fun e => no (e ▸ hz.2)
    simpa [labels,zy] using hz.1
  exact eq ▸ r

theorem zero_flag {K : List Nat} {t : Nat} (no : t∈K → False) :
    flag K t = 0 := ite_eq_right no

theorem charge {K : List Nat} (meet : Meet K) (r t : Nat) :
    flag K r + flag K t ≤ 1 + flag K (r &&& t) := by
  have hx := flag_small K r
  have hy := flag_small K t
  have h : flag K r = 1 → flag K t = 1 → flag K (r &&& t) = 1 :=
    fun mx my => (flag_iff _ _).mpr (meet r ((flag_iff _ _).mp mx) t ((flag_iff _ _).mp my))
  omega

#print axioms make_world
#print axioms Rank.toggle
#print axioms singleAt
end
end H7Triangle
