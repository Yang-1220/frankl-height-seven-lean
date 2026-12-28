import H7ThreeAlternates

/-! Distinct shared half-incidences at a retaining sender.
An overlap between proposed pairs forces the full two triples into
the shared pool. A third pair either supplies a fresh point directly
or forces the full third triple there as well. -/
namespace H7Three
open FranklGenerators H7Exchange H7RankCap H7Saturation H7Core H7QTwo Classical
noncomputable section
universe u
variable {α : Type u} {F : Region α → Prop} {L : List (Region α)}
variable {A B D E M H N : Region α} {S T : List α} {x y z w : α}
variable {a b c : α} {g : α → Region α} {r : Nat}

variable {U V W X Y Z marks sends : List α}


def Overlap (U V : List α) : Prop := ∃ t ∈ U, t ∈ V

theorem concat_fresh (nu : U.Nodup) (nv : V.Nodup) (n : ¬ Overlap U V) :
    (U ++ V).Nodup := by
  refine List.nodup_append.mpr ⟨nu,nv,?_⟩
  intro i hi j hj e
  exact n ⟨i,hi,e.symm ▸ hj⟩

theorem concat_sub (su : U ⊆ T) (sv : V ⊆ T) : U ++ V ⊆ T := by
  intro t ht
  exact (List.mem_append.mp ht).elim (fun h => su h) (fun h => sv h)

theorem OfferPair.all_shared (u : OfferPair F S g M E A T x U)
    (v : OfferPair F S g M E B T y V) (s : System F) (lines : ChoiceLines F S g)
    (miss : ∀ t ∈ pick S (g y), ¬ A t) : pick S (g y) ⊆ pick S (Shared F M E) := by
  intro t ht
  obtain ⟨ts,mt,et⟩ := gapped.mp (v.source.increments s lines v.land ht)
  exact picked.mpr ⟨ts,mt,et,A,u.other.lower,u.other.different,miss t ht⟩

theorem OfferPair.both (u : OfferPair F S g M E A T x U)
    (v : OfferPair F S g M E B T y V) (s : System F) (lines : ChoiceLines F S g)
    (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) (over : Overlap U V) :
    (∀ t ∈ pick S (g x), ¬ B t) ∧ (∀ t ∈ pick S (g y), ¬ A t) := by
  obtain ⟨t,h,k⟩ := over
  exact ⟨v.cross u.source s lines hx xy (u.valid t h).1 (v.valid t k).2,
    u.cross v.source s lines hy (Ne.symm xy) (v.valid t k).1 (u.valid t h).2⟩

theorem OfferPair.four (u : OfferPair F S g M E A T x U)
    (v : OfferPair F S g M E B T y V) (s : System F) (p : Selection F S)
    (lines : ChoiceLines F S g) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
    4 ≤ (pick S (Shared F M E)).length := by
  by_cases h : Overlap U V
  · obtain ⟨nx,ny⟩ := u.both v s lines hx hy xy h
    have := u.source.at_least_five v.source s p lines xy
      (v.all_shared u s lines nx) (u.all_shared v s lines ny)
    omega
  · have b := (concat_fresh u.nd v.nd h).length_le_of_subset
      (concat_sub (u.shared s lines) (v.shared s lines))
    simpa [u.len,v.len] using b

theorem OfferPair.six_overlap (u : OfferPair F S g M E A T x U)
    (v : OfferPair F S g M E B T y V) (w' : OfferPair F S g M E D T z W)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (over : Overlap U V) :
    6 ≤ (pick S (Shared F M E)).length := by
  obtain ⟨nx,ny⟩ := u.both v s lines hx hy xy over
  have xs := v.all_shared u s lines nx
  have ys := u.all_shared v s lines ny
  obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < W.length by rw [w'.len]; decide)
  have zt := (w'.valid t ht).1
  by_cases xt : t ∈ pick S (g x)
  · have nz := v.cross w'.source s lines hz (Ne.symm yz) zt (nx t xt)
    exact u.source.at_least_six v.source w'.source s p lines xy xz yz xs ys
      (v.all_shared w' s lines nz)
  by_cases yt : t ∈ pick S (g y)
  · have nz := u.cross w'.source s lines hz (Ne.symm xz) zt (ny t yt)
    exact u.source.at_least_six v.source w'.source s p lines xy xz yz xs ys
      (u.all_shared w' s lines nz)
  obtain ⟨Z',nd,len,sub⟩ := u.source.five_list v.source s p lines xy
  have out : t ∉ Z' := fun h => (sub t h).elim xt yt
  have env : t :: Z' ⊆ pick S (Shared F M E) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact w'.shared s lines ht
    · exact (sub i mem).elim (fun h => xs h) (fun h => ys h)
  have b := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset env
  simpa [len] using b

theorem OfferPair.six (u : OfferPair F S g M E A T x U)
    (v : OfferPair F S g M E B T y V) (w' : OfferPair F S g M E D T z W)
    (s : System F) (p : Selection F S) (lines : ChoiceLines F S g)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    6 ≤ (pick S (Shared F M E)).length := by
  by_cases h : Overlap U V
  · exact u.six_overlap v w' s p lines hx hy hz xy xz yz h
  by_cases i : Overlap U W
  · exact u.six_overlap w' v s p lines hx hz hy xz xy (Ne.symm yz) i
  by_cases j : Overlap V W
  · exact v.six_overlap w' u s p lines hy hz hx yz (Ne.symm xy) (Ne.symm xz) j
  have n : ¬ Overlap (U ++ V) W := by
    rintro ⟨t,h',k⟩
    exact (List.mem_append.mp h').elim (fun l => i ⟨t,l,k⟩) (fun l => j ⟨t,l,k⟩)
  have nd := concat_fresh (concat_fresh u.nd v.nd h) w'.nd n
  have b := nd.length_le_of_subset (concat_sub
    (concat_sub (u.shared s lines) (v.shared s lines)) (w'.shared s lines))
  simpa [u.len,v.len,w'.len] using b

#check OfferPair.six
#print axioms OfferPair.four
#print axioms OfferPair.six_overlap
#print axioms OfferPair.six
end
end H7Three
