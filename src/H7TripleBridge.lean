import H7PetalKernel

/-! The three exterior toggles are NOT given in a privileged order.
Saturation forces one outside the rank-six target and either petal may
be the one in their closure. These lemmas choose the catalogue orientation. -/
namespace H7TripleBridge
open FranklGenerators H7Exchange H7RankCap H7Branches H7Ordered H7OrderedBasis
open H7OrderedMargins H7MaskMap H7MaskLayer H7MaskSingle H7MaskNormalize H7PetalKernel Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {s : Schedule α}
variable {M D : Region α} {L : List (Region α)} {J : List α}
variable {p a i j u v w : α}

structure Terminals (F : Region α → Prop) (p a i j : α) : Prop where
  nd : [p,a,i,j].Nodup
  tp : Terminal F p
  ta : Terminal F a
  ti : Terminal F i
  tj : Terminal F j
  unique : ∀ h r t, r ≠ h → t ≠ h → sing F h r → sing F h t → r=t

structure Base (F : Region α → Prop) (M : Region α) (p a i j : α) : Prop
    extends Terminals F p a i j where
  target : F M
  depth : Depth F (pair F p a) 4
  minimum : Minimum F (pair F p a) M [i,j]
  core : pair F i j a

def Triple (F : Region α → Prop) (p a i j : α) (s : Schedule α) (J : List α) :=
  First F s (labels [p,a,i,j]) ∧ J.Nodup ∧ J.length = 3 ∧
  Active F s (labels [p,a,i,j]) (labels [a,i,j]) (labels J) ∧
  cl F (labels J) a ∧ (cl F (labels J) i ∨ cl F (labels J) j)

theorem swap_last (a i j : α) : labels [a,i,j] = labels [a,j,i] := by
  funext b
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
  rw [show (b=i ∨ b=j) = (b=j ∨ b=i) from propext or_comm]

theorem swap_four (p a i j : α) : labels [p,a,i,j] = labels [p,a,j,i] := by
  funext b
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
  rw [show (b=i ∨ b=j) = (b=j ∨ b=i) from propext or_comm]

theorem Base.flip (b : Base F M p a i j) (closed : ClosedWhenGood F) : Base F M p a j i := by
  have nd := b.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nd
  have ji : j ≠ i := fun eq => nd.2.2.1 eq.symm
  have nd' : [p,a,j,i].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun h => nd.1 (h.imp_right Or.symm),fun h => nd.2.1 h.symm,ji,nd.2.2.2⟩
  have r := flip_minimum closed (depth_closed F b.depth) b.target b.minimum
  exact ⟨⟨nd',b.tp,b.ta,b.tj,b.ti,b.unique⟩,b.target,b.depth,r,by
    rw [flip_pair F j i]; exact b.core⟩

theorem Base.flower (b : Base F M p a i j) (f : Family F L)
    (bot : F zero) (cap : Cap F 6) : Depth F (cl F (labels [a,i,j])) 3 := by
  have q := faces (counts f bot).good f.meets cap b.depth b.target b.minimum
  have nd := b.nd
  simp only [List.nodup_cons] at nd
  have ai : a ≠ i := fun e => nd.2.1 (by simp [e])
  have ij : i ≠ j := fun e => nd.2.2.1 (by simp [e])
  have fX := depth_closed F q.dx
  have r3 := flower_depth f bot b.ta ai ij b.core fX
    (q.ax.1 _ (H7Exchange.right F p a)) q.xx q.xy
  have fr := depth_closed F r3
  have sub : Incl (labels [a,i,j]) (pair F i j) := by
    simp [Incl,labels,b.core,H7Exchange.left,H7Exchange.right]
  have fc := (counts f bot).good _ ⟨_,fr,sub⟩
  have eq : cl F (labels [a,i,j]) = pair F i j := incl_antisymm
    ((cl_le_iff _ fr).mpr sub) (pair_le fc (extensive F _ _ (by simp [labels]))
      (extensive F _ _ (by simp [labels])))
  exact eq.symm ▸ r3

theorem has_exterior (b : Base F M p a i j) (f : Family F L)
    (bot : F zero) (cap : Cap F 6) (nd : J.Nodup) (len : J.length = 3)
    (active : Active F s (labels [p,a,i,j]) (labels [a,i,j]) (labels J)) :
    ∃ h ∈ J, ¬ M h := by
  apply Classical.byContradiction
  intro none
  have all : ∀ h ∈ J, M h := fun h mem => Classical.byContradiction (fun out => none ⟨h,mem,out⟩)
  have good := (counts f bot).good
  have q := faces good f.meets cap b.depth b.target b.minimum
  have inA := incl_trans q.ax.1 q.xm.1
  have mp := inA _ (H7Exchange.left F p a)
  have ma := inA _ (H7Exchange.right F p a)
  have mi := q.xm.1 _ q.xx
  have mj := q.ym.1 _ q.yy
  have sub : Incl (labels [a,i,j]) M := by simp [Incl,labels,ma,mi,mj]
  have dep := b.flower f bot cap
  obtain ⟨g⟩ := active
  obtain ⟨d6,inc⟩ := depth_grow good dep b.target ((cl_le_iff _ b.target).mpr sub)
    all g.branches.off.lift nd
  rw [len] at d6
  have eq : grow F (cl F (labels [a,i,j])) J = M :=
    Classical.byContradiction (fun ne =>
      Nat.not_succ_le_self 6 (cap _ _ (Depth.next d6 b.target ⟨inc,ne⟩)))
  obtain ⟨T,ft,m,on⟩ := g.branches.allOn
  have aT : Incl (labels [a,i,j]) T := by rw [← m]; exact fun _ h => h.2
  have iT : Incl (grow F (cl F (labels [a,i,j])) J) T := by
    apply (grow_le_iff F ft _ _).mpr
    exact fun z hz => hz.elim ((cl_le_iff _ ft).mpr aT _) (on _)
  rw [eq] at iT
  have pT : proj (labels [p,a,i,j]) T p := ⟨by simp [labels],iT p mp⟩
  rw [m] at pT
  exact (List.nodup_cons.mp b.nd).1 pT

theorem reorder (nd : J.Nodup) (len : J.length = 3) (exterior : ∃ h ∈ J, ¬ M h) :
    ∃ u v w, [u,v,w].Nodup ∧ labels J = labels [u,v,w] ∧ ¬ M u := by
  match J with
  | [x,y,z] =>
    obtain ⟨h,mem,out⟩ := exterior
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,_,_,nd,rfl,out⟩
    · refine ⟨_,x,z,?_,?_,out⟩
      · simpa using (List.Perm.swap x h [z]).nodup_iff.mpr nd
      · exact funext (fun t => propext (List.Perm.swap x h [z]).symm.mem_iff)
    · refine ⟨_,x,y,?_,?_,out⟩
      · have perm : [h,x,y].Perm [x,y,h] :=
          (List.Perm.swap x h [y]).trans (List.Perm.cons _ (List.Perm.swap y h []))
        exact perm.nodup_iff.mpr nd
      · have perm : [h,x,y].Perm [x,y,h] :=
          (List.Perm.swap x h [y]).trans (List.Perm.cons _ (List.Perm.swap y h []))
        exact funext (fun _ => propext perm.symm.mem_iff)
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem orient (b : Base F M p a i j) (first : First F s (labels [p,a,i,j]))
    (nd : [u,v,w].Nodup)
    (active : Active F s (labels [p,a,i,j]) (labels [a,i,j]) (labels [u,v,w]))
    (ax : cl F (labels [u,v,w]) a) (xx : cl F (labels [u,v,w]) i) (out : ¬ M u) :
    ∃ B : Alphabet α, Roots F B ∧ CubicEvent F B M := by
  have dis : ∀ x ∈ [p,a,i,j], x ∉ [u,v,w] := by
    intro x mem z
    obtain ⟨g⟩ := active
    exact (first.1 _).mp (g.inside x z) mem
  have nd7 : [p,a,i,j,u,v,w].Nodup := by
    have n := b.nd
    simp only [List.nodup_cons] at n
    have pp := dis p (by simp)
    have aa := dis a (by simp)
    have ii := dis i (by simp)
    have jj := dis j (by simp)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at n nd pp aa ii jj ⊢
    exact ⟨fun h => n.1 (by rcases h with z|z|z|z <;> simp_all),
      fun h => n.2.1 (by rcases h with z|z|z <;> simp_all),
      fun h => n.2.2.1 (by rcases h with z|z <;> simp_all),jj,nd⟩
  let B : Alphabet α := ⟨p,a,i,j,u,v,w,nd7⟩
  exact ⟨B,⟨b.tp,b.ta,b.ti,b.tj,b.unique⟩,
      ⟨b.target,b.depth,b.minimum,b.core,⟨s,active⟩,ax,xx,out⟩⟩

theorem assemble (b : Base F M p a i j) (f : Family F L) (bot : F zero) (cap : Cap F 6)
    (t : Triple F p a i j s J) :
    ∃ B : Alphabet α, Roots F B ∧ CubicEvent F B M := by
  obtain ⟨first,nd,len,active,ax,side⟩ := t
  obtain ⟨u,v,w,nd3,eq,out⟩ := reorder nd len (has_exterior b f bot cap nd len active)
  rw [eq] at active ax side
  rcases side with xx|yy
  · exact orient b first nd3 active ax xx out
  · rw [swap_four p a i j] at first active
    rw [swap_last a i j] at active
    exact orient (b.flip (counts f bot).good) first nd3 active ax yy out

#print axioms Base.flower
#print axioms has_exterior
#print axioms reorder
#print axioms orient
#print axioms assemble
end
end H7TripleBridge
