import H7LeafSix
/-! Turning mixed switches and retained vertices into three genuinely
independent original labels. This allows deleting P by restriction. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}

variable {X Y : List α} {t u v : α}

theorem ActualOn (act : Active F s S W (labels J)) :
    ∃ M, F M ∧ Incl W M ∧ (∀ z∈J, M z) ∧ ∀ x, S x → M x → W x := by
  obtain ⟨M,fm,e,on⟩ := (Classical.choice act).branches.allOn
  exact ⟨M,fm,by rw [←e]; exact fun _ h => h.2,on,
    fun x sx mx => e ▸ (show proj S M x from ⟨sx,mx⟩)⟩

theorem addSwitches (act : Active F s S W (labels J)) (wp : W p)
    (nx : X.Nodup) (nj : J.Nodup) (sub : ∀ x∈X, W x)
    (drop : ∀ x∈X, ∃ V, Active F s S V (labels J) ∧ V p ∧ ¬V x ∧
      ∀ y∈X, y ≠ x → V y) : Independent F p (X ++ J) := by
  have off := (Classical.choice act).branches.off
  obtain ⟨M,fm,wm,on,_⟩ := ActualOn act
  refine ⟨List.nodup_append.mpr ⟨nx,nj,?_⟩,
    ⟨M,fm,wm _ wp,fun x m => (List.mem_append.mp m).elim (fun h => wm _ (sub x h)) (on x)⟩,?_⟩
  · intro x mx y my eq
    obtain ⟨N,_,wn,no,_⟩ := off y my
    exact no (eq ▸ wn _ (sub x mx))
  · intro x mx
    rcases List.mem_append.mp mx with xe|xe
    · obtain ⟨V,av,vp,vx,rest⟩ := drop x xe
      obtain ⟨N,fn,vn,on',back⟩ := ActualOn av
      have sx := subset_retained act x (sub x xe)
      refine ⟨N,fn,force fn (vn _ vp),fun e => vx (back x sx e),?_⟩
      intro y my ne
      exact (List.mem_append.mp my).elim (fun h => vn _ (rest y h ne)) (on' y)
    · obtain ⟨N,fn,wn,no,others⟩ := off x xe
      refine ⟨N,fn,force fn (wn _ wp),no,?_⟩
      intro y my ne
      exact (List.mem_append.mp my).elim (fun h => wn _ (sub y h)) (fun h => others y h ne)

theorem stripTriple (c : System F L G) (lp : Leaf F p)
    (act : Active F s S (labels (p::Y)) (labels J))
    (nx : X.Nodup) (nj : J.Nodup) (len : (X++J).length=3)
    (sub : ∀ x∈X, x∈Y)
    (recover : ∀ T, F T → (∀ x∈X, T x) → (∀ z∈J, T z) → ∀ y∈Y, T y)
    (drop : ∀ x∈X, ∃ V, Active F s S V (labels J) ∧ V p ∧ ¬V x ∧
      ∀ y∈X, y ≠ x → V y) :
    Active F s S (labels Y) (labels J) := by
  have ind := addSwitches act (by simp [labels]) nx nj
    (fun x h => List.mem_cons_of_mem p (sub x h)) drop
  have no := no_forced_three c lp len ind
  have w : ∃ T, F T ∧ Incl (labels (X++J)) T ∧ ¬T p := by
    apply Classical.byContradiction
    intro not
    exact no (fun T ft sub' => Classical.byContradiction (fun nt => not ⟨T,ft,sub',nt⟩))
  obtain ⟨T,ft,allT,tp⟩ := w
  have tx : ∀ x∈X, T x := fun x m => allT x (List.mem_append.mpr (Or.inl m))
  have tj : ∀ z∈J, T z := fun z m => allT z (List.mem_append.mpr (Or.inr m))
  have ty := recover T ft tx tj
  have eq : proj (labels (p::Y)) T = labels Y := by
    apply incl_antisymm
    · intro z hz
      exact (List.mem_cons.mp hz.1).resolve_left (fun e => tp (e ▸ hz.2))
    · exact fun z m => ⟨List.mem_cons_of_mem p m,ty z m⟩
  exact eq ▸ (Classical.choice act).restrict c.family.meets ft tj

theorem stripSingle (c : System F L G) (lp : Leaf F p)
    (px : p ≠ x) (py : p ≠ y) (ne : x ≠ y)
    (act : Active F s S (labels [p,x,y]) (labels [h]))
    (ax : Active F s S (labels [p,x]) (labels [h]))
    (ay : Active F s S (labels [p,y]) (labels [h])) :
    Active F s S (labels [x,y]) (labels [h]) := by
  refine stripTriple c lp act (X:=[x,y]) (by simp [ne]) (by simp) (by simp) (fun _ e => e)
    (fun _ _ h _ => h) ?_
  intro z m
  simp at m
  rcases m with rfl|rfl
  · exact ⟨_,ay,by simp [labels],by simp [labels]; grind,by simp [labels]⟩
  · exact ⟨_,ax,by simp [labels],by simp [labels]; grind,by simp [labels]⟩

theorem stripDouble (c : System F L G) (lp : Leaf F p) (ne : u ≠ v)
    (act : Active F s S (labels [p,x]) (labels [u,v]))
    (other : Active F s S V (labels [u,v])) (vp : V p) (vx : ¬V x) :
    Active F s S (labels [x]) (labels [u,v]) := by
  refine stripTriple c lp act (X:=[x]) (by simp) (by simp [ne]) (by simp) (fun _ e => e)
    (fun _ _ h _ => h) ?_
  intro z m
  have e : z=x := by simpa using m
  exact ⟨_,other,vp,e.symm ▸ vx,by simp [e]⟩

theorem stripMinimum (c : System F L G) (lp : Leaf F p) (ne : u ≠ v)
    (act : Active F s S (labels [p,x,y]) (labels [u,v]))
    (hit : pair F u v x)
    (other : Active F s S V (labels [u,v])) (vp : V p) (vy : ¬V y) :
    Active F s S (labels [x,y]) (labels [u,v]) := by
  refine stripTriple c lp act (X:=[y]) (by simp) (by simp [ne]) (by simp) (by simp) ?_ ?_
  · intro T ft ty on
    have tx := pair_le ft (on u (by simp)) (on v (by simp)) _ hit
    simp at ty
    simp [tx,ty]
  · intro z m
    have e : z=y := by simpa using m
    exact ⟨_,other,vp,e.symm ▸ vy,by simp [e]⟩

theorem singleEdge (c : System F L G) (lp : Leaf F p)
    (tx : Terminal F x) (ne : p ≠ x)
    (act : Active F s S (labels [p,x,y]) (labels [h])) :
    Active F s S (labels [x]) (labels [h]) ∨ Active F s S (labels [x,y]) (labels [h]) := by
  have wx : labels [p,x,y] x := by simp [labels]
  have res := single_restrict c act wx
  have no := (single_sep c lp tx ne act (by simp [labels]) wx).2
  by_cases e : pair F x h y
  · right
    have eq : proj (labels [p,x,y]) (pair F x h) = labels [x,y] := by
      apply incl_antisymm
      · intro z hz
        exact (List.mem_cons.mp hz.1).resolve_left (fun ez => no (ez ▸ hz.2))
      · intro z mz
        refine ⟨List.mem_cons_of_mem p mz,?_⟩
        simp [labels] at mz
        exact mz.elim (fun ez => ez.symm ▸ left F x h) (fun ez => ez.symm ▸ e)
    exact eq ▸ res
  · left
    have eq : proj (labels [p,x,y]) (pair F x h) = labels [x] := by
      apply incl_antisymm
      · intro z hz
        have m : z ∈ [x,y] := (List.mem_cons.mp hz.1).resolve_left (fun ez => no (ez ▸ hz.2))
        have hzy : z ≠ y := fun ez => e (ez ▸ hz.2)
        simpa [labels,hzy] using m
      · exact incl_one.mpr ⟨wx,left F x h⟩
    exact eq ▸ res

structure Quad (F : Region α → Prop) (p : α) (I : List α) : Prop where
  nd : (p::I).Nodup
  terms : ∀ x∈p::p::I, Terminal F x
  fr : Forced F p I

theorem Quad.permute (q : Quad F p I) (pr : I.Perm J) : Quad F p J := by
  have back : ∀ t ∈ J, t ∈ I := fun _ m => pr.mem_iff.mpr m
  refine ⟨(pr.cons p).nodup_iff.mp q.nd,
    fun t m => q.terms t (((pr.cons p).cons p).mem_iff.mpr m),
    ⟨pr.nodup_iff.mp q.fr.1.nd,?_,q.fr.1.off.weaken back⟩,?_⟩
  · obtain ⟨T,ft,tp,on⟩ := q.fr.1.on
    exact ⟨T,ft,tp,fun t m => on t (back t m)⟩
  · rw [←permed pr]; exact q.fr.2

theorem Quad.pairZero (q : Quad F p I) (c : System F L G) (lp : Leaf F p)
    (mx : x∈I) (my : y∈I) (ne : x ≠ y) :
    Active F s (labels (p::p::I)) (labels [x,y]) zero := by
  have fxy := c.counts.pair ne
  have no : ¬ pair F x y p := by
    intro pp
    have h : Depth F (pair F x y) 4 :=
      q.fr.1.upper c lp (J:=[x,y]) (by simp [mx,my]) (by simp [ne])
        fxy pp (by simp [left F x y,right F x y])
    have := c.pc x y ne fxy 4 h
    omega
  apply empty_index.mpr
  refine ⟨_,fxy,?_⟩
  apply incl_antisymm
  · intro z m
    have mz : z∈I := by
      have ne' : z ≠ p := fun e => no (e ▸ m.2)
      simpa [labels,ne'] using m.1
    by_cases zx : z=x
    · simp [labels,zx]
    by_cases zy : z=y
    · simp [labels,zy]
    obtain ⟨N,fn,_,nz,rest⟩ := q.fr.1.off z mz
    exact False.elim (nz (pair_le fn (rest x mx (Ne.symm zx)) (rest y my (Ne.symm zy)) _ m.2))
  · intro z mz
    have mz' : z ∈ I := by
      simp [labels] at mz
      grind
    exact ⟨List.mem_cons_of_mem p (List.mem_cons_of_mem p mz'),extensive F _ _ mz⟩

theorem quad_exists (c : System F L G) (lp : Leaf F p) : ∃ a b d t, Quad F p [a,b,d,t] := by
  obtain ⟨I,len,ts,f⟩ := forced_four c lp
  have out : p ∉ I := fun m => f.1.off.out m (single_self F p)
  match I with
  | [a,b,d,t] =>
    refine ⟨a,b,d,t,List.nodup_cons.mpr ⟨out,f.1.nd⟩,?_,f⟩
    intro z m
    rcases List.mem_cons.mp m with e|e
    · exact e.symm ▸ term c lp
    rcases List.mem_cons.mp e with e|e
    · exact e.symm ▸ term c lp
    exact ts z e
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

#print axioms stripTriple
#print axioms singleEdge
#print axioms quad_exists
end
end H7Leaf
