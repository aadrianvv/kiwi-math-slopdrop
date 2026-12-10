module

public import KiwiLean.Wave9_6MatchingCore

public section
namespace KiwiLean.Wave9_6
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem ordered_two_parts_clique (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (E : V → V → Prop) (X Y Z : Finset V) (ord : Y.card ≤ X.card)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, G.colour x y ≠ none → E x y)
    (hxz : ∀ x ∈ X, ∀ z ∈ Z, G.colour x z ≠ none → E x z)
    (hzz : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.colour u v ≠ none → E u v) :
    ∃ M, IsMatching E M ∧ used M ⊆ X∪Y∪Z ∧
      (X.card+Y.card+Z.card ≤ 2*M.card+4*b+1 ∨ Y.card+Z.card ≤ M.card+2*b) := by
  classical
  obtain ⟨M,hm,hmj,hmS,hmc⟩ := dense_join_matching G hb E X Y xy hxy
  rw [min_eq_right ord] at hmc
  let A := X \ used M
  have hac : A.card + M.card = X.card := by
    have h := (hm.card_used_inter_join xy hmj).1
    have le : M.card ≤ X.card := h ▸ card_le_card inter_subset_right
    dsimp [A]; rw [card_sdiff,h]; omega
  obtain ⟨N,hn,hnj,hnS,hnc⟩ := dense_join_matching G hb E A Z (xz.mono_left sdiff_subset)
    (fun x hx => hxz x (mem_sdiff.mp hx).1)
  let B := Z \ used N
  have hbc : B.card + N.card = Z.card := by
    have h := (hn.card_used_inter_join (xz.mono_left (show A ⊆ X from sdiff_subset)) hnj).2
    have le : N.card ≤ Z.card := h ▸ card_le_card inter_subset_right
    dsimp [B]; rw [card_sdiff,h]; omega
  obtain ⟨K,hk,hkS,hkc⟩ := dense_clique_matching G hb E B
    (fun u hu v hv => hzz u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1)
  have mz : Disjoint (used M) Z := (disjoint_union_left.mpr ⟨xz,yz⟩).mono_left hmS
  have mn : Disjoint (used M) (used N) := (disjoint_union_right.mpr
    ⟨(show Disjoint (used M) A from disjoint_sdiff_self_right),mz⟩).mono_right hnS
  obtain ⟨hmn,cmn⟩ := hm.union hn mn
  have hmk : Disjoint (used (M∪N)) (used K) := by
    rw [used_union]
    exact (disjoint_union_left.mpr ⟨mz.mono_right sdiff_subset,disjoint_sdiff_self_right⟩).mono_right hkS
  obtain ⟨hall,call⟩ := hmn.union hk hmk
  refine ⟨_,hall,?_,?_⟩
  · rw [used_union,used_union]
    exact union_subset (union_subset (hmS.trans subset_union_left)
      (hnS.trans (union_subset_union (sdiff_subset.trans subset_union_left) Subset.rfl)))
      (hkS.trans (sdiff_subset.trans subset_union_right))
  · rw [call,cmn]
    rcases le_total A.card Z.card with h | h
    · rw [min_eq_left h] at hnc
      omega
    · rw [min_eq_right h] at hnc
      omega

/-- A nearly complete three-part region with Z a clique has a matching
within O(b) of the usual two obstructions: half the order and the complement
of the larger independent part. -/
theorem dense_two_parts_and_clique (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (E : V → V → Prop) (X Y Z : Finset V)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (edges : ∀ x ∈ X∪Y∪Z, ∀ y ∈ X∪Y∪Z, x ≠ y → ¬(x ∈ X ∧ y ∈ X) →
      ¬(x ∈ Y ∧ y ∈ Y) → G.colour x y ≠ none → E x y) :
    ∃ M, IsMatching E M ∧ used M ⊆ X∪Y∪Z ∧
      (X.card+Y.card+Z.card ≤ 2*M.card+4*b+1 ∨ min X.card Y.card+Z.card ≤ M.card+2*b) := by
  have hxy (x) (hx : x ∈ X) (y) (hy : y ∈ Y) := edges x (by simp [hx]) y (by simp [hy])
    (xy.forall_ne_finset hx hy) (fun h => disjoint_left.mp xy h.2 hy)
    (fun h => disjoint_left.mp xy hx h.1)
  have hyx (y) (hy : y ∈ Y) (x) (hx : x ∈ X) := edges y (by simp [hy]) x (by simp [hx])
    (xy.forall_ne_finset hx hy).symm (fun h => disjoint_left.mp xy h.1 hy)
    (fun h => disjoint_left.mp xy hx h.2)
  have XZ (x) (hx : x ∈ X) (z) (hz : z ∈ Z) := edges x (by simp [hx]) z (by simp [hz])
    (xz.forall_ne_finset hx hz) (fun h => disjoint_left.mp xz h.2 hz)
    (fun h => disjoint_left.mp yz h.2 hz)
  have YZ (y) (hy : y ∈ Y) (z) (hz : z ∈ Z) := edges y (by simp [hy]) z (by simp [hz])
    (yz.forall_ne_finset hy hz) (fun h => disjoint_left.mp xz h.2 hz)
    (fun h => disjoint_left.mp yz h.2 hz)
  have ZZ (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) (hne : z ≠ w) := edges z (by simp [hz]) w (by simp [hw])
    hne (fun h => disjoint_left.mp xz h.2 hw) (fun h => disjoint_left.mp yz h.2 hw)
  rcases le_total Y.card X.card with h | h
  · simpa only [min_eq_right h] using ordered_two_parts_clique G hb E X Y Z h xy xz yz hxy XZ ZZ
  · simpa only [union_comm Y X,Nat.add_comm Y.card X.card,min_eq_left h] using
      ordered_two_parts_clique G hb E Y X Z h xy.symm yz xz hyx YZ ZZ

#print axioms dense_two_parts_and_clique
end KiwiLean.Wave9_6
