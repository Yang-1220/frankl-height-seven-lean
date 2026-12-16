import H7LeafDefect
/-! Lower rank bounds from the actual pair of branch trees. -/
namespace H7Leaf
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis H7OrderedMargins Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L H K : List (Region α)} {G J I : List α}
variable {s : Schedule α} {S W U T V A B : Region α} {p b x y z i j h : α} {r : Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a d : α}

variable {t u v : α}

theorem contained (ft : F T) (on : Incl V T) : Incl (cl F V) T :=
  (cl_le_iff F ft).mpr on

theorem restrictDepth (c : System F L G) (act : Active F s S W (labels I))
    (sub : ∀ z∈J, z∈I) (nd : J.Nodup) (inc : Incl V W) (dep : Depth F (cl F V) r)
    (ft : F T) (tv : Incl V T) (on : ∀ z∈J, T z) : Depth F T (r + J.length) := by
  have off : OffRows F V J := by
    intro x hx
    obtain ⟨N,fn,wn,no,others⟩ := (Classical.choice act).branches.off x (sub x hx)
    exact ⟨N,fn,incl_trans inc wn,no,fun y m => others y (sub y m)⟩
  have h := depth_grow c.good dep ft (contained ft tv) on off.lift nd
  exact depth_mono h.1 ft h.2

theorem Defect.swapD (q : Defect F p a b d i j) : Defect F p a d b i j := by
  have n := q.nd
  have terms := q.terms
  obtain ⟨s,ab,ad⟩ := q.alive
  have per := (List.Perm.swap d b []).cons a
  rw [permed (per.cons p)] at ab ad
  refine ⟨q.q.permute per,?_,?_,q.nleaf,q.hit,s,ad,ab⟩
  · simp at n ⊢; grind
  · simp at terms ⊢; grind

theorem Defect.switch (q : Defect F p a b d i j)
    (tbd : t ∈ [b,d]) :
    ∃ s, Active F s (labels [p,a,b,d]) (labels [p,a,t]) (labels [i,j]) := by
  obtain ⟨s,ab,ad⟩ := q.alive
  simp at tbd
  exact ⟨s,tbd.elim (fun eq => eq.symm ▸ ab) (fun eq => eq.symm ▸ ad)⟩

theorem Defect.top (q : Defect F p a b d i j) :
    ∃ N, F N ∧ N p ∧ N a ∧ N b ∧ N i ∧ N j ∧ ¬N d := by
  obtain ⟨s,ab,_⟩ := q.alive
  obtain ⟨M,fm,eq,on⟩ := (Classical.choice ab).branches.allOn
  have inW : Incl (labels [p,a,b]) M := by rw [←eq]; exact fun _ h => h.2
  refine ⟨M,fm,inW p (by simp [labels]),inW a (by simp [labels]),inW b (by simp [labels]),
    on i (by simp),on j (by simp),?_⟩
  intro md
  have nd := q.nd
  have dh : labels [p,a,b] d := eq ▸
    (show proj (labels [p,a,b,d]) M d from ⟨by simp [labels],md⟩)
  simp [labels] at nd dh
  grind

theorem Defect.overP (q : Defect F p a b d i j) (c : System F L G) (lp : Leaf F p)
    (tbd : t ∈ [b,d])
    (js : ∀ z∈J, z∈[a,t]) (jn : J.Nodup)
    (ks : ∀ z∈I, z∈[i,j]) (kn : I.Nodup)
    (ft : F T) (tp : T p) (jt : ∀ z∈J, T z) (kt : ∀ z∈I, T z) :
    Depth F T (2 + J.length + I.length) := by
  obtain ⟨s,act⟩ := q.switch tbd
  have sub : ∀ z ∈ J, z ∈ [a,b,d] := by
    intro z m
    have := js z m
    simp at this tbd ⊢
    grind
  have sv : Incl (labels (p::J)) (labels [p,a,t]) := by
    intro z m
    exact (List.mem_cons.mp m).elim (fun e => by simp [labels,e])
      (fun e => List.mem_cons_of_mem p (js z e))
  have tv : Incl (labels (p::J)) T := by
    intro z m
    exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ tp) (jt z)
  have fv := c.good _ ⟨_,ft,tv⟩
  have ev := extensive F (labels (p::J))
  have dep := q.q.fr.1.upper c lp sub jn fv (ev _ (by simp [labels]))
    (fun z m => ev z (List.mem_cons_of_mem p m))
  exact restrictDepth c act ks kn sv dep ft tv kt

theorem Defect.extend (q : Defect F p a b d i j) (c : System F L G)
    (ft : F T) (td : T d) (sub : Incl V (labels [p,a,b,i,j])) (tv : Incl V T)
    (dep : ∀ N, F N → Incl V N → Depth F N r) : Depth F T (r+1) := by
  obtain ⟨M,fm,mp,ma,mb,mi,mj,md⟩ := q.top
  have vm : Incl V M := incl_trans sub (by simp [Incl,labels,mp,ma,mb,mi,mj])
  have no : ¬ cl F V d := fun h => md (contained fm vm _ h)
  exact rise (dep _ (c.good _ ⟨_,ft,tv⟩) (extensive F V)) ft (contained ft tv) no td

theorem Defect.no_all (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tb : T b) (td : T d) (ti : T i) (tj : T j) : False := by
  have ta := pair_le ft ti tj _ q.hit
  have tp := q.q.fr.2 T ft (by simp [Incl,labels,ta,tb,td])
  have n := q.nd
  simp at n
  have dep : Depth F T 7 := by
    refine q.extend c ft td (V := labels [p,a,b,i,j]) (fun _ h => h)
      (by simp [Incl,labels,tp,ta,tb,ti,tj]) ?_
    intro N fn nv
    exact q.overP c lp (t:=b) (J:=[a,b]) (I:=[i,j])
      (by simp) (fun _ m => m) (by simp; grind) (fun _ m => m) (by simp; grind)
      fn (nv _ (by simp [labels])) (fun _ m => nv _ (by simp [labels] at m ⊢; grind))
      (fun _ m => nv _ (by simp [labels] at m ⊢; grind))
  have := c.cap _ _ dep
  omega

theorem Defect.principal (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tp : T p) (ta : T a) (tb : T b) (td : T d) :
    Depth F T 5 :=
  q.q.fr.1.upper c lp (J:=[a,b,d]) (fun _ m => m) q.q.fr.1.nd ft tp
    (by simp [ta,tb,td])

theorem Defect.patu (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tp : T p) (ta : T a) (tt : T t) (tu : T u)
    (tbd : t ∈ [b,d]) (uij : u ∈ [i,j]) : Depth F T 5 := by
  have n := q.nd
  exact q.overP c lp tbd (J:=[a,t]) (I:=[u]) (fun _ m => m) (by simp at n tbd ⊢; grind)
    (by simpa using uij) (by simp) ft tp (by simp [ta,tt]) (by simp [tu])

theorem Defect.paij (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tp : T p) (ta : T a) (ti : T i) (tj : T j) :
    Depth F T 5 := by
  have n := q.nd
  exact q.overP c lp (t:=b) (J:=[a]) (I:=[i,j]) (by simp) (by simp) (by simp)
    (fun _ m => m) (by simp at n ⊢; grind) ft tp (by simp [ta]) (by simp [ti,tj])

theorem Defect.pbdu (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tp : T p) (tb : T b) (td : T d)
    (tu : T u) (uij : u ∈ [i,j]) : Depth F T 5 := by
  refine q.extend c ft td (V:=labels [p,b,u]) (by simp [Incl,labels] at uij ⊢; grind)
    (by simp [Incl,labels,tp,tb,tu]) ?_
  intro N fn nv
  exact q.overP c lp (t:=b) (J:=[b]) (I:=[u]) (by simp) (by simp) (by simp)
    (by simpa using uij) (by simp) fn (nv _ (by simp [labels]))
    (by simpa using nv b (by simp [labels])) (by simpa using nv u (by simp [labels]))

theorem Defect.patij (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tp : T p) (ta : T a) (tt : T t)
    (ti : T i) (tj : T j) (tbd : t ∈ [b,d]) : Depth F T 6 := by
  have n := q.nd
  exact q.overP c lp tbd (J:=[a,t]) (I:=[i,j]) (fun _ m => m) (by simp at n tbd ⊢; grind)
    (fun _ m => m) (by simp at n ⊢; grind) ft tp (by simp [ta,tt]) (by simp [ti,tj])

theorem Defect.pabdu (q : Defect F p a b d i j) (c : System F L G)
    (lp : Leaf F p) (ft : F T) (tp : T p) (ta : T a) (tb : T b) (td : T d)
    (tu : T u) (uij : u ∈ [i,j]) : Depth F T 6 := by
  refine q.extend c ft td (V:=labels [p,a,b,u]) (by simp [Incl,labels] at uij ⊢; grind)
    (by simp [Incl,labels,tp,ta,tb,tu]) ?_
  intro N fn nv
  exact q.patu c lp fn (nv _ (by simp [labels])) (nv _ (by simp [labels]))
    (nv b (by simp [labels])) (nv u (by simp [labels])) (by simp) uij

theorem Defect.atSwitch (q : Defect F p a b d i j) (c : System F L G)
    (ft : F T) (ta : T a) (tt : T t) (tbd : t∈[b,d])
    (sub : ∀ u∈J, u∈[i,j]) (nd : J.Nodup) (on : ∀ u∈J, T u) :
    Depth F T (2+J.length) := by
  have n := q.nd
  have ne : a ≠ t := by simp at n tbd; grind
  obtain ⟨s,act⟩ := q.switch tbd
  have termt := q.terms t (by simp at tbd ⊢; grind)
  exact restrictDepth c act sub nd (V:=labels [a,t]) (by simp [Incl,labels])
    (termPair c termt ne) ft (by simp [Incl,labels,ta,tt]) on

theorem Defect.atij (q : Defect F p a b d i j) (c : System F L G)
    (ft : F T) (ta : T a) (tt : T t) (ti : T i) (tj : T j)
    (tbd : t ∈ [b,d]) : Depth F T 4 := by
  have n := q.nd
  exact q.atSwitch c ft ta tt tbd (J:=[i,j]) (fun _ m => m) (by simp at n ⊢; grind)
    (by simp [ti,tj])

theorem Defect.atu (q : Defect F p a b d i j) (c : System F L G)
    (ft : F T) (ta : T a) (tt : T t) (tu : T u)
    (tbd : t ∈ [b,d]) (uij : u∈[i,j]) : Depth F T 3 :=
  q.atSwitch c ft ta tt tbd (J:=[u]) (by simpa using uij) (by simp) (by simp [tu])

theorem Defect.ij (q : Defect F p a b d i j) (c : System F L G)
    (ft : F T) (ti : T i) (tj : T j) : Depth F T 3 := by
  have n := q.nd
  obtain ⟨s,act,_⟩ := q.alive
  exact depth_over c (by simp at n ⊢; grind : [i,j].Nodup) act
    (incl_one.mpr (by simp [labels])) (d_one c a) ft
    (incl_one.mpr (pair_le ft ti tj _ q.hit)) (by simp [ti,tj])

theorem Defect.bdu (q : Defect F p a b d i j) (c : System F L G)
    (ft : F T) (tb : T b) (td : T d) (tu : T u) (uij : u∈[i,j]) : Depth F T 3 := by
  have n := q.nd
  refine q.extend c ft td (V:=labels [b,u]) (by simp [Incl,labels] at uij ⊢; grind)
    (by simp [Incl,labels,tb,tu]) ?_
  intro N fn nv
  have ne : b ≠ u := by simp at n uij; grind
  have termu := q.terms u (by simp at uij ⊢; grind)
  exact depth_mono (termPair c termu ne) fn (contained fn nv)

#print axioms Defect.no_all
#print axioms Defect.pabdu
#print axioms Defect.atij
#print axioms Defect.bdu
end
end H7Leaf
