import H7LeafQuadDouble

/-!
Any leaf is impossible in the original row family under pair cap three.
No restriction on the number of leaves, ground size, or transversal.
-/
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


theorem no_quad (c : System F L G) (lp : Leaf F p) (q : Quad F p [a,b,d,t]) : False := by
  obtain ⟨s,J,H,fst,nd,ex,pos⟩ :=
    testPositive c (labels [p,p,a,b,d,t]) (votes [p,p,a,b,d,t]) (all_votes _)
      (fun _ _ _ ex => zeroQ c lp q ex)
  match J with
  | [] =>
    have e : labels ([] : List α) = zero := by funext z; simp [labels,zero]
    rw [e] at ex
    have := zeroQ c lp q ex
    omega
  | [h] => exact Int.not_lt_of_ge (singleQ c lp q fst ex) pos
  | [u,v] => exact Int.not_lt_of_ge (doubleQ c lp q (by simpa using nd) ex) pos
  | _::_::_::_ => exact Int.not_lt_of_ge (highQ c lp q nd ex (by simp)) pos

theorem no_leaf (c : System F L G) (p : α) : ¬ Leaf F p := by
  intro lp
  obtain ⟨_,_,_,_,q⟩ := quad_exists c lp
  exact no_quad c lp q

theorem isolated (c : System F L G) (p : α) : F (labels [p]) := by
  have eq : sing F p = labels [p] := by
    apply incl_antisymm
    · intro x hx
      have h : x=p := Classical.byContradiction fun n => no_leaf c p ⟨x,n,hx⟩
      simp [labels,h]
    · exact incl_one.mpr (single_self F p)
  exact eq ▸ c.family.singles p

/-- Direct interface exposing every assumption; singleton rows are derived,
not assumed. -/
theorem singleton_rows (family : Family F L) (stars : Stars F) (bot : F zero)
    (cap : Cap F 6) (pc : PairCap F 3) (ng : G.Nodup) (all : ∀ x, x∈G) :
    ∀ p, F (labels [p]) :=
  isolated (L:=L) (G:=G) ⟨family,bot,stars,cap,pc,ng,all⟩

#print axioms no_leaf
#print axioms isolated
#print axioms singleton_rows
end
end H7Leaf
