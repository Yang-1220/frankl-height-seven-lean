import H7TriangleTrial
/-! If the minimum of a positive double is peripheral, it gives a
second ridge. Otherwise we produce a concrete Five configuration. -/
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


theorem Rank.double (q : Rank F I r) (ctx : World F L G)
    (act : Active F s S W (labels [i,j])) (ne : i≠j) (sub : Incl (labels I) W)
    (ji : i∈J) (jj : j∈J)
    (enough : ∀ T, F T → Incl (labels J) T → Incl (labels I) T) :
    Rank F J (r+2) := by
  intro T ft on
  have it := enough T ft on
  exact depth_over ctx.toSystem (by simp [ne]) act sub (q.dep ctx ft it) ft it
    (by simp [on _ ji,on _ jj])

theorem Trial.witness (q : Trial F M a b c d)
    (act : Active F s (labels [a,b,c,d]) (labels [a,b,d]) (labels [i,j])) :
    ∃ N, F N ∧ N a ∧ N b ∧ N d ∧ N i ∧ N j ∧ ¬N c := by
  obtain ⟨N,fn,wn,on,back⟩ := in_actual act
  refine ⟨N,fn,wn a (by simp [labels]),wn b (by simp [labels]),wn d (by simp [labels]),
    on i (by simp),on j (by simp),?_⟩
  intro nc
  have h := back c (by simp [labels]) nc
  have n := q.q.sq.nd
  simp [labels] at h n
  grind

theorem Trial.escape (q : Trial F M a b c d) (ctx : World F L G)
    (act : Active F s (labels [a,b,c,d]) (labels [a,b,d]) (labels [i,j]))
    (mu : u∈[i,j]) : ¬ M u := by
  intro um
  obtain ⟨N,fn,na,nb,_,ni,nj,nc⟩ := q.witness act
  have h : Rank F [a,b,u] 4 := q.q.ab.toggle ctx act (by simp [Incl,labels])
    (D:=[u]) (by simpa using mu) (by simp) (by simp [Incl,labels]) (by simp [Incl,labels])
  have nu : N u := by simp at mu; grind
  have high : Rank F [a,b,u,c] 5 := h.separate ctx (by simp [Incl,labels])
    (by simp) fn (by simp [Incl,labels,na,nb,nu]) nc
  have dep := high M q.fm (by
    have ma := q.mem a (by simp [labels])
    have mb := q.mem b (by simp [labels])
    have mc := q.mem c (by simp [labels])
    simp [Incl,labels,ma,mb,mc,um])
  have := q.high _ dep
  omega

theorem Trial.peripheral (q : Trial F M a b c d) (ctx : World F L G)
    (win : Bid F a b c d s i j H)
    (hit : pair F i j a)
    (ac : Active F s (labels [a,b,c,d]) (labels [a]) (labels [i,j])) : False := by
  let K := box [a,b,c,d] H
  have na := win.new ctx q.q.sq.nd
  have ne := win.ne
  have more : singles K < triples K := win.more
  have m1 := (flag_iff K 1).mpr ((t4_1 q.q.sq.nd win.ex).mpr ac)
  have no14 : flag K 14 = 0 := by
    apply zero_flag
    intro h
    have ha := double_forces ((t4_14 q.q.sq.nd win.ex).mp h) (by simp [labels]) hit
    simp [labels] at ha na
    grind
  have has : Active F s (labels [a,b,c,d]) (labels [a,b,c]) (labels [i,j]) ∨
      (Active F s (labels [a,b,c,d]) (labels [a,b,d]) (labels [i,j]) ∧
       Active F s (labels [a,b,c,d]) (labels [a,c,d]) (labels [i,j])) := by
    have := flag_small K 7
    have := flag_small K 11
    have := flag_small K 13
    unfold singles triples at more
    by_cases y : flag K 7 = 1
    · exact Or.inl ((t4_7 q.q.sq.nd win.ex).mp ((flag_iff _ _).mp y))
    · exact Or.inr ⟨(t4_11 q.q.sq.nd win.ex).mp ((flag_iff K 11).mp (by omega)),
        (t4_13 q.q.sq.nd win.ex).mp ((flag_iff K 13).mp (by omega))⟩
  have out : ∀ u∈[i,j], ¬ M u := by
    intro u mu
    rcases has with abc|⟨abd,_⟩
    · exact fun m => off_actual abc mu (q.eq.symm ▸ m)
    · exact q.escape ctx abd mu
  have ab : Rank F [b,i,j] 5 := by
    have sub : ∀ T, F T → Incl (labels [b,i,j]) T → Incl (labels [a,b]) T := by
      intro T ft on
      have ha := pair_le ft (on i (by simp [labels])) (on j (by simp [labels])) _ hit
      simp [Incl,labels,ha,on b (by simp [labels])]
    rcases has with abc|⟨abd,_⟩
    · exact q.q.ab.double ctx abc ne (by simp [Incl,labels]) (by simp) (by simp) sub
    · exact q.q.ab.double ctx abd ne (by simp [Incl,labels]) (by simp) (by simp) sub
  have ca : Rank F [c,i,j] 5 := by
    have sub : ∀ T, F T → Incl (labels [c,i,j]) T → Incl (labels [c,a]) T := by
      intro T ft on
      have ha := pair_le ft (on i (by simp [labels])) (on j (by simp [labels])) _ hit
      simp [Incl,labels,ha,on c (by simp [labels])]
    rcases has with abc|⟨_,acd⟩
    · exact q.q.ca.double ctx abc ne (by simp [Incl,labels]) (by simp) (by simp) sub
    · exact q.q.ca.double ctx acd ne (by simp [Incl,labels]) (by simp) (by simp) sub
  apply no_ridge ctx (a:=b) (b:=c) (c:=i) (d:=j)
  refine ⟨by simp at na ⊢; grind,q.q.bc,win.pair3 ctx hit (by simp),
    (q.other ctx (out i (by simp))).sq.bcd,(q.other ctx (out j (by simp))).sq.bcd,ab,ca,?_⟩
  rcases has with abc|⟨abd,_⟩
  · apply q.q.sq.abc.double ctx abc ne (fun _ h => h) (by simp) (by simp)
    intro T ft on
    have ha := pair_le ft (on i (by simp [labels])) (on j (by simp [labels])) _ hit
    simp [Incl,labels,ha,on b (by simp [labels]),on c (by simp [labels])]
  · obtain ⟨N,fn,_,nb,_,ni,nj,nc⟩ := q.witness abd
    exact ab.separate ctx (by simp [Incl,labels]) (by simp) fn
      (by simp [Incl,labels,nb,ni,nj]) nc

theorem Trial.auxiliary (q : Trial F M a b c d) (ctx : World F L G)
    (win : Bid F a b c d s i j H)
    (hit : pair F i j d)
    (ac : Active F s (labels [a,b,c,d]) (labels [d]) (labels [i,j]))
    (abd : Active F s (labels [a,b,c,d]) (labels [a,b,d]) (labels [i,j]))
    (acd : Active F s (labels [a,b,c,d]) (labels [a,c,d]) (labels [i,j])) :
    Five F a b c i j := by
  have n := win.new ctx q.q.sq.nd
  have ne := win.ne
  have ij := win.pair3 ctx hit (by simp)
  have up : ∀ x∈[a,b,c], Rank F [x,i,j] 4 := by
    intro x mx
    have no : ¬ pair F i j x := by
      intro yes
      have eq := double_forces ac (by simp [labels] at mx ⊢; grind) yes
      simp [labels] at n mx eq
      grind
    exact ij.except ctx (by simp [Incl,labels]) (by simp) no
  have h1 : Rank F [a,b,i,j] 6 := by
    apply q.q.sq.abd.double ctx abd ne (fun _ h => h) (by simp) (by simp)
    intro T ft on
    have td := pair_le ft (on i (by simp [labels])) (on j (by simp [labels])) _ hit
    simp [Incl,labels,td,on a (by simp [labels]),on b (by simp [labels])]
  have h2 : Rank F [a,c,i,j] 6 := by
    apply q.q.sq.acd.double ctx acd ne (fun _ h => h) (by simp) (by simp)
    intro T ft on
    have td := pair_le ft (on i (by simp [labels])) (on j (by simp [labels])) _ hit
    simp [Incl,labels,td,on a (by simp [labels]),on c (by simp [labels])]
  obtain ⟨N,fn,na,nb,_,ni,nj,nc⟩ := q.witness abd
  have h3 : Rank F [b,c,i,j] 5 :=
    (up b (by simp)).separate ctx (by simp [Incl,labels]) (by simp) fn
      (by simp [Incl,labels,nb,ni,nj]) nc
  have no : Rank F [a,b,c,i,j] 7 :=
    h1.separate ctx (by simp [Incl,labels]) (by simp) fn
      (by simp [Incl,labels,na,nb,ni,nj]) nc
  refine ⟨by simp at n ⊢; grind,q.other ctx (q.escape ctx abd (by simp)),
    q.other ctx (q.escape ctx abd (by simp)),
    up _ (by simp),up _ (by simp),up _ (by simp),h1,h2,h3,?_⟩
  intro T ft on
  have := ctx.cap _ _ (no T ft on)
  omega

theorem cycPerm : [a,b,c,d].Perm [b,c,a,d] :=
  (List.Perm.swap b a [c,d]).trans ((List.Perm.swap c a [d]).cons b)

theorem Trial.rotateBid (q : Trial F M a b c d) (ctx : World F L G)
    (win : Bid F a b c d s i j H) : Bid F b c a d s i j H :=
  win.rotate ctx q.cycle.q.sq cycPerm

theorem cycleActive (ac : Active F s (labels [a,b,c,d]) W U) :
    Active F s (labels [b,c,a,d]) W U := by
  rw [←cycle4]
  exact ac

theorem Trial.min_auxiliary (q : Trial F M a b c d) (ctx : World F L G)
    (win : Bid F a b c d s i j H) :
    pair F i j d ∧ Active F s (labels [a,b,c,d]) (labels [d]) (labels [i,j]) := by
  obtain ⟨x,hx,hit,ac⟩ := win.hit ctx
  have rot := q.rotateBid ctx win
  simp at hx
  rcases hx with e|e|e|e
  · subst x
    exact False.elim (q.peripheral ctx win hit ac)
  · subst x
    exact False.elim (q.cycle.peripheral ctx rot hit (cycleActive ac))
  · subst x
    exact False.elim (q.cycle.cycle.peripheral ctx (q.cycle.rotateBid ctx rot)
      hit (cycleActive (cycleActive ac)))
  · subst x
    exact ⟨hit,ac⟩

theorem Trial.toFive (q : Trial F M a b c d) (ctx : World F L G) :
    ∃ x y z i j, Five F x y z i j := by
  obtain ⟨s,i,j,H,w⟩ := q.bid ctx
  obtain ⟨hit,ac⟩ := q.min_auxiliary ctx w
  let K := box [a,b,c,d] H
  have more : singles K < triples K := w.more
  have hd := (flag_iff K 8).mpr ((t4_8 q.q.sq.nd w.ex).mpr ac)
  have f7 : flag K 7 = 0 := by
    apply zero_flag
    intro m
    have at' := double_forces ((t4_7 q.q.sq.nd w.ex).mp m) (by simp [labels]) hit
    exact q.out (q.mem _ at')
  have f11 := flag_small K 11
  have f13 := flag_small K 13
  have f14 := flag_small K 14
  unfold singles triples at more
  have two : (11∈K ∧ 13∈K) ∨ (14∈K ∧ 11∈K) ∨ (13∈K ∧ 14∈K) := by
    simp only [←flag_iff]
    omega
  have rot := q.rotateBid ctx w
  have rot2 := q.cycle.rotateBid ctx rot
  rcases two with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact ⟨a,b,c,i,j,q.auxiliary ctx w hit ac
      ((t4_11 q.q.sq.nd w.ex).mp e) ((t4_13 q.q.sq.nd w.ex).mp f)⟩
  · have abd := cycleActive ((t4_11 q.q.sq.nd w.ex).mp f)
    rw [permed (List.Perm.swap b a [d])] at abd
    exact ⟨b,c,a,i,j,q.cycle.auxiliary ctx rot hit (cycleActive ac)
      (cycleActive ((t4_14 q.q.sq.nd w.ex).mp e)) abd⟩
  · have acd := cycleActive (cycleActive ((t4_13 q.q.sq.nd w.ex).mp e))
    have bcd := cycleActive (cycleActive ((t4_14 q.q.sq.nd w.ex).mp f))
    rw [permed (List.Perm.swap c a [d])] at acd
    rw [permed (List.Perm.swap c b [d])] at bcd
    exact ⟨c,a,b,i,j,q.cycle.cycle.auxiliary ctx rot2 hit (cycleActive (cycleActive ac))
      acd bcd⟩

theorem triangle_to_five (ctx : World F L G) (fm : F M) (tri : H7Three.TriangleAt F M) :
    ∃ a b c i j, Five F a b c i j := by
  obtain ⟨dep,high,a,b,c,nd,eq,ab,bc,ca⟩ := tri
  obtain ⟨d,out⟩ := ctx.out fm
  have q := Trial.origin ctx fm dep high nd eq (Rank.of_dep ab) (Rank.of_dep bc)
    (Rank.of_dep ca) out
  exact q.toFive ctx

#print axioms Trial.peripheral
#print axioms Trial.auxiliary
#print axioms triangle_to_five
end
end H7Triangle
