import H7ThreeNegative

/-! The rank-three-core target. The three canonical, protected
recovery rows all contribute to the same simultaneous bank. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}

open H7Line
variable {rate : Region α → α → Int}

variable {u : Sheet α} {f : Region α → Sheet α}


theorem three_subtotal {h : Region α → Int}
    (nd : L.Nodup) (nn : ∀ E ∈ L, 0 ≤ h E)
    (na : [A,B,D].Nodup) (fa : A ∈ L) (fb : B ∈ L) (fd : D ∈ L) :
    h A + h B + h D ≤ mass L h := by
  have ab : A ≠ B := fun e => (List.nodup_cons.mp na).1 (by simp [e])
  have ad : A ≠ D := fun e => (List.nodup_cons.mp na).1 (by simp [e])
  have bd : B ≠ D := fun e => (List.nodup_cons.mp (List.nodup_cons.mp na).2).1 (by simp [e])
  let val := fun E =>
    (if E = A then h A else 0) + (if E = B then h B else 0) + (if E = D then h D else 0)
  have le : mass L val ≤ mass L h := by
    apply mass_le
    intro E fe
    by_cases ea : E = A
    · subst E; simp [val,ab,ad]
    by_cases eb : E = B
    · subst E; simp [val,ea,bd]
    by_cases ed : E = D
    · subst E; simp [val,ea,eb]
    simp [val,ea,eb,ed,nn E fe]
  unfold val at le
  rw [mass_add,mass_add,spike nd,spike nd,spike nd,
    ite_eq_left fa,ite_eq_left fb,ite_eq_left fd] at le
  exact le

def bonus (p q : Nat) : Int := if p = 3 then (if q = 2 then 12 else 9) else 6

theorem Guard.no_share (u : Guard (real L) S M a b c)
    (rows : Rows L 6) (weak : Weak L) (s : System (real L))
    (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (t : TriplePlan (real L) S g M 3 a b c)
    (two : selectedCount S a b c = 2) (tight : (ext S M).length = 3)
    (small : (gap S M (face (real L) M a b)).length < 3) :
    share L S (f (face (real L) M a b)) (face (real L) M a b) M = 0 := by
  apply Classical.byContradiction; intro h
  have none := (share_data h).2.1
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (ext S M).length by omega)
  have e := u.tight_two rows weak s p lines t two tight small hz
  obtain ⟨zs,nz⟩ := exterior.mp hz
  have hit : z ∈ tickets L S (face (real L) M a b) top :=
    ticked.mpr ⟨zs,fun h' => nz (u.lower.lt.1 z h'),e⟩
  rw [none] at hit
  simp at hit

theorem Guard.gain (u : Guard (real L) S M a b c)
    (q : Book (real L) S g f) (rows : Rows L 6) (weak : Weak L)
    (s : System (real L)) (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (dm : Depth (real L) M 6) (t : TriplePlan (real L) S g M 3 a b c) :
    bonus (ext S M).length (selectedCount S a b c) ≤
      spare L S g f M (face (real L) M a b) := by
  let E := face (real L) M a b
  have v : Stash (real L) M E (pair (real L) a b) := Or.inl u.baseline
  have bankHigh := v.bank_protected (g := g) rows.nodup u.safe
  have pos : 1 ≤ (gap S M E).length := u.positive
  have cap : share L S (f E) E M ≤ 6 := share_cap.2
  have hi := ((q M u.lower.high).high dm).1
  have gapPlus := ((q E u.lower.low).post_block M).gaps s p lines
  have max : bonus (ext S M).length (selectedCount S a b c) ≤ 12 := by
    unfold bonus; split <;> first | omega | (split <;> omega)
  change _ ≤ spare L S g f M E
  unfold spare toll
  rw [hi]
  by_cases used : posted (real L) g E M (f E) = []
  · rw [used,List.length_nil]
    by_cases tight : (ext S M).length = 3
    · by_cases small : (gap S M E).length ≤ 1
      · by_cases two : selectedCount S a b c = 2
        · have zero : share L S (f E) E M = 0 :=
            u.no_share rows weak s p lines t two tight (by change (gap S M E).length < 3; omega)
          omega
        · have three : share L S (f E) E M ≤ 3 := (share_low u.lower tight).2 small
          have fix : bonus (ext S M).length (selectedCount S a b c) = 9 := by
            simp [bonus,tight,two]
          omega
      · omega
    · have fix : bonus (ext S M).length (selectedCount S a b c) = 6 := by simp [bonus,tight]
      omega
  · have extra := gapPlus.2 used
    omega

theorem TriplePlan.gain (t : TriplePlan (real L) S g M 3 a b c)
    (q : Book (real L) S g f) (rows : Rows L 6) (weak : Weak L)
    (s : System (real L)) (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (d : GapRow (real L) M 3)
    (many : 2 ≤ selectedCount S a b c) :
    (hit S c : Int) * bonus (ext S M).length (selectedCount S a b c) ≤
      spare L S g f M (face (real L) M a b) := by
  by_cases h : c ∈ S
  · have b := (t.best.guard d many h).gain q rows weak s p lines d.depth t
    simpa [hit,h] using b
  · have b := q.tall s rows.nodup p lines d.closed (shorten d.dk (by decide)) _
      t.payC.dir.lower.low
    simpa [hit,h] using b

theorem TriplePlan.sum_gain (t : TriplePlan (real L) S g M 3 a b c)
    (q : Book (real L) S g f) (rows : Rows L 6) (weak : Weak L)
    (s : System (real L)) (p : Selection (real L) S) (lines : ChoiceLines (real L) S g)
    (d : GapRow (real L) M 3)
    (many : 2 ≤ selectedCount S a b c) :
    (selectedCount S a b c : Int) * bonus (ext S M).length (selectedCount S a b c) ≤
      mass L (spare L S g f M) := by
  have nn := q.tall s rows.nodup p lines d.closed (shorten d.dk (by decide))
  have subtotal := three_subtotal rows.nodup nn t.faces t.payC.dir.lower.low
    t.payA.dir.lower.low t.payB.dir.lower.low
  have r1 : selectedCount S b c a = selectedCount S a b c := by unfold selectedCount; omega
  have r2 : selectedCount S c a b = selectedCount S a b c := by unfold selectedCount; omega
  have c0 := t.gain q rows weak s p lines d many
  have a0 := (t.rotate d).gain q rows weak s p lines d (r1.symm ▸ many)
  have b0 := ((t.rotate d).rotate d).gain q rows weak s p lines d (r2.symm ▸ many)
  rw [r1] at a0
  rw [r2] at b0
  have eq : (selectedCount S a b c : Int) =
      (hit S a : Int) + (hit S b : Int) + (hit S c : Int) := by
    unfold selectedCount; omega
  rw [eq,Int.add_mul,Int.add_mul]
  omega

#check TriplePlan.sum_gain
#print axioms three_subtotal
#print axioms Guard.no_share
#print axioms Guard.gain
#print axioms TriplePlan.gain
#print axioms TriplePlan.sum_gain
end
end H7Three
