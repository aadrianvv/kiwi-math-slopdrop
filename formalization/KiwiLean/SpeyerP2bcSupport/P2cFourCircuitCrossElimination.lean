module

public import KiwiLean.SpeyerP2bcSupport.P2cFourCircuitSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators

variable {E : Type} [Fintype E]

structure FourPairType (M : Matroid E) (C D : Set E) where
  left : Set E
  right : Set E
  split : Disjoint left right
  cover : left∪right=C
  lcard : left.ncard=2
  rcard : right.ncard=2
  lCircuit : M.IsCircuit (D∪left)
  rCircuit : M.IsCircuit (D∪right)
  exhaustive : ∀ J, M.IsCircuit J→J⊆C∪D→J=C ∨ J=D∪left ∨ J=D∪right

theorem exists_fourPairType {M : Matroid E} {C D : Set E} (hC : M.IsCircuit C)
    (hD : (M ／ C).IsCircuit D) (hn : ¬M.IsCircuit D)
    (hMax : ∀ K, M.IsCircuit K → K.ncard ≤ C.ncard) (hc4 : C.ncard=4) (hd2 : D.ncard=2) :
    Nonempty (FourPairType M C D) := by
  obtain ⟨A,B,h1,h2,h3,h4,h5,h6,h7⟩ := four_circuit_crossing_split M hC hD hn hMax hc4 hd2
  exact ⟨⟨A,B,h1,h2,h3,h4,h5,h6,h7⟩⟩

omit [Fintype E] in
theorem fourPairType_left_subset {M : Matroid E} {C D : Set E} (q : FourPairType M C D) :
    q.left⊆C := Eq.mp (congrArg (fun S : Set E => q.left⊆S) q.cover) subset_union_left

omit [Fintype E] in
theorem fourPairType_right_subset {M : Matroid E} {C D : Set E} (q : FourPairType M C D) :
    q.right⊆C := Eq.mp (congrArg (fun S : Set E => q.right⊆S) q.cover) subset_union_right

theorem preserved_two_set_if_subset {A B : Set E} (h : A⊆B) (hA : A.ncard=2) (hB : B.ncard=2) :
    A=B := Set.eq_of_subset_of_ncard_le h (by omega)

theorem crossing_two_complement_pair {M : Matroid E} {C D F : Set E} (t : FourPairType M C D)
    (s : FourPairType M C F) (hn₁ : s.left≠t.left) (hn₂ : s.left≠t.right) :
    ∃ c∈t.left∩s.left, let W := (t.left∪s.left)\{c}
      W.ncard=2 ∧ W⊆C ∧ ¬t.left⊆W ∧ ¬t.right⊆W ∧ ¬s.left⊆W ∧ ¬s.right⊆W := by
  have K : ¬Disjoint t.left s.left := by
    intro hd
    have H : s.left⊆t.right := by
      intro i hi
      have g : i∈t.left∪t.right := t.cover.symm ▸ fourPairType_left_subset s hi
      exact g.resolve_left (fun h=> disjoint_left.mp hd h hi)
    exact hn₂ (preserved_two_set_if_subset H s.lcard t.rcard)
  obtain ⟨c,hct,hcs⟩ := not_disjoint_iff_nonempty_inter.mp K
  let W := (t.left∪s.left)\{c}
  have ni : (t.left∩s.left).ncard=1 := by
    have H := ncard_le_ncard (inter_subset_left : t.left∩s.left⊆t.left)
    have hI := (ncard_pos (s:=t.left∩s.left)).mpr ⟨c,hct,hcs⟩
    have E₀ : (t.left∩s.left).ncard≠2 := by
      intro q
      have t' := preserved_two_set_if_subset (inter_subset_left : t.left∩s.left⊆t.left) q t.lcard
      have s' := preserved_two_set_if_subset (inter_subset_right : t.left∩s.left⊆s.left) q s.lcard
      exact hn₁ (s'.symm.trans t')
    have q := t.lcard
    omega
  have hu := ncard_union_add_ncard_inter t.left s.left
  have hW := ncard_sdiff_singleton_add_one (show c∈t.left∪s.left from Or.inl hct)
  have w2 : W.ncard=2 := by
    change W.ncard+1=(t.left∪s.left).ncard at hW
    have := t.lcard
    have := s.lcard
    omega
  have hWtc : (W∩t.left).Nonempty := by
    have hc := ncard_sdiff_singleton_add_one hct
    have := t.lcard
    obtain ⟨i,hi⟩ := (ncard_pos (s:=t.left\{c})).mp (by omega)
    exact ⟨i,⟨Or.inl hi.1,hi.2⟩,hi.1⟩
  have hWsc : (W∩s.left).Nonempty := by
    have hc := ncard_sdiff_singleton_add_one hcs
    have := s.lcard
    obtain ⟨i,hi⟩ := (ncard_pos (s:=s.left\{c})).mp (by omega)
    exact ⟨i,⟨Or.inr hi.1,hi.2⟩,hi.1⟩
  refine ⟨c,⟨hct,hcs⟩,w2,sdiff_subset.trans (union_subset (fourPairType_left_subset t)
      (fourPairType_left_subset s)),?_,?_,?_,?_⟩
  · intro hn; exact (hn hct).2 rfl
  · intro hn
    obtain ⟨i,hi,hj⟩ := hWtc
    have q := preserved_two_set_if_subset hn t.rcard w2
    exact disjoint_left.mp t.split hj (q.symm ▸ hi)
  · intro hn; exact (hn hcs).2 rfl
  · intro hn
    obtain ⟨i,hi,hj⟩ := hWsc
    have q := preserved_two_set_if_subset hn s.rcard w2
    exact disjoint_left.mp s.split hj (q.symm ▸ hi)

#print axioms crossing_two_complement_pair
end KiwiLean.Speyer.Structure.Cells
