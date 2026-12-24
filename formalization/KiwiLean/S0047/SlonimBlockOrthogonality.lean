import KiwiLean.S0047.SlonimEmbedding
import KiwiLean.S0047.SlonimCrossPair

/-! Blockwise vanishing for the genuine injection. Distinct tableau allocations
with incompatible bottom/top label sets have zero flipped Hermitian pairing. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl
open scoped TensorProduct

lemma orbitVector_real (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) :
    star (orbitVector m g).val = (orbitVector m g).val := by
  classical
  have b : star (base m).val = (base m).val := by
    let := Fintype.ofFinite (columnGroup (stairRowTableau m))
    unfold base
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,star_sum,star_smul]
    apply Finset.sum_congr rfl
    intro k _
    change star (signC k.val) • star (wordRep _ _ k.val (staircaseWord m)) =
      signC k.val • wordRep _ _ k.val (staircaseWord m)
    have hz : star (staircaseWord m) = staircaseWord m := polytabloidTensor_real _ _
    simp only [wordRep_star,hz,signC_def,star_intCast]
  change star (signC g • wordRep _ _ g (base m).val) = signC g • wordRep _ _ g (base m).val
  simp only [star_smul,wordRep_star,b,signC_def,star_intCast]

lemma entry_forces_edge (m : ℕ) (g h : Equiv.Perm (Fin (staircase m).card))
    (i : Fin (staircase m).card) (hn : dotProduct (pairFlip _ _ (orbitVector m g).val) (orbitVector m h).val ≠ 0) :
    (color m g i).val+(color m h i).val < m := by
  classical
  let r := color m g; let s := color m h
  have E := congrFun (congrFun (flipped_entry_ferrers m g h hn) (r i)) (s i)
  have hc : 0 < cellCount r s (r i) (s i) := by
    unfold cellCount
    exact_mod_cast Finset.card_pos.mpr (show (Finset.univ.filter fun k => r k = r i ∧ s k = s i).Nonempty from
      ⟨i,by simp⟩)
  change cellCount r s (r i) (s i) = stairCell m (r i) (s i) at E
  rw [E] at hc
  by_contra he
  exact (ne_of_gt hc) (ite_eq_right he)

def orbitColorWord (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) :=
  repeatedTarget m ∘ (g⁻¹ : Equiv.Perm (Fin (staircase m).card))

theorem embedding_expansion (m : ℕ) (x : (tabloidOrbit m).toSubmodule) :
    (embedding m x).val = ∑ g : Equiv.Perm (Fin (staircase m).card), x.val (orbitColorWord m g) • (orbitVector m g).val := by
  change (∑ g : Equiv.Perm (Fin (staircase m).card), x.val (orbitColorWord m g) • orbitVector m g).val = _
  rw [Submodule.coe_sum]; rfl

theorem allocation_pair_zero (m : ℕ) (x y : (tabloidOrbit m).toSubmodule)
    (h : ∀ g h : Equiv.Perm (Fin (staircase m).card), x.val (orbitColorWord m g) ≠ 0 →
      y.val (orbitColorWord m h) ≠ 0 → ∃ i, m ≤ (color m g i).val+(color m h i).val) :
    dotProduct (pairFlip _ _ (embedding m x).val) (star (embedding m y).val) = 0 := by
  classical
  rw [embedding_expansion,embedding_expansion,map_sum,star_sum]
  simp only [map_smul,sum_dotProduct,dotProduct_sum,star_smul,orbitVector_real,smul_dotProduct,dotProduct_smul]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hy : y.val (orbitColorWord m k) = 0
  · rw [hy,star_zero,zero_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro g _
  by_cases hx : x.val (orbitColorWord m g) = 0
  · rw [hx,zero_smul,smul_zero]
  obtain ⟨i,hi⟩ := h g k hx hy
  have he : dotProduct (pairFlip _ _ (orbitVector m g).val) (orbitVector m k).val = 0 := by
    by_contra hn
    exact (Nat.not_lt_of_ge hi) (entry_forces_edge m g k i hn)
  rw [he,smul_zero,smul_zero]

/-- Every target possessing a nonzero vector supported on pairwise incompatible
tabloid allocations embeds in both exchange sectors of the specified cyclic module. -/
theorem signed_cyclic_of_allocation (m : ℕ) {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (f : Representation.IntertwiningMap (spechtRep t) (signTwist (tabloidOrbit m).toRepresentation))
    (z : Specht t) (hz : f z ≠ 0)
    (h : ∀ g k : Equiv.Perm (Fin (staircase m).card), (f z).val (orbitColorWord m g) ≠ 0 →
      (f z).val (orbitColorWord m k) ≠ 0 → ∃ i, m ≤ (color m g i).val+(color m k i).val) :
    HasSignedCyclic t true ∧ HasSignedCyclic t false := by
  apply signed_cyclic_of_orthogonal t ((embedding m).comp f) z
  · intro he; apply hz
    exact embedding_injective m ((Subtype.ext he).trans (map_zero (embedding m)).symm)
  · exact allocation_pair_zero m (f z) (f z) h

#print axioms allocation_pair_zero
#print axioms signed_cyclic_of_allocation
end
end KiwiLean.S0047.Slonim
