module

public import KiwiLean.SpeyerP2bcSupport.P2bBalancedTropicalTotal
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem transversal_true_mem {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (true,i) ∈ Finset.univ.image (transversalLabel T) ↔ i∈T := by
  simp [transversalLabel]

theorem transversal_false_mem {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (false,i) ∈ Finset.univ.image (transversalLabel T) ↔ i∉T := by
  simp [transversalLabel]

theorem transversal_euler_zero_if_bad_color_count {n : ℕ} (M : Matroid (Fin n))
    (hbal : n = 2*M.eRank.toNat) (w₁ w₂ : Fin n→ℝ) (T : Finset (Fin n))
    (hT : T.card≠M.eRank.toNat) :
    stableMixedEuler M w₁ w₂ ∅ (Finset.univ.image (transversalLabel T))=0 := by
  let A := Finset.univ.image (transversalLabel T)
  have H : fineTropicalCoefficient M w₁ w₂ A=0 := by
    by_cases h : T.card<M.eRank.toNat
    · apply fineTropicalCoefficient_zero_without_avoiding_base M w₁ w₂ A false
      rintro ⟨B,hB,hA⟩
      have sub : B⊆(T : Set (Fin n)) := fun i hi => by
        by_contra ht
        exact hA i hi ((transversal_false_mem T i).mpr ht)
      have H := ncard_le_ncard sub
      rw [Set.ncard_coe_finset] at H
      have E := congrArg ENat.toNat hB.encard_eq_eRank
      change B.ncard=M.eRank.toNat at E
      omega
    · apply fineTropicalCoefficient_zero_without_avoiding_base M w₁ w₂ A true
      have hCard : T.card ≤ n := by simpa using Finset.card_le_univ T
      rintro ⟨B,hB,hA⟩
      have sub : B⊆((Finset.univ\T : Finset (Fin n)) : Set (Fin n)) := fun i hi =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ht=>hA i hi ((transversal_true_mem T i).mpr ht)⟩
      have H := ncard_le_ncard sub
      rw [Set.ncard_coe_finset,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ,Fintype.card_fin] at H
      have E := congrArg ENat.toNat hB.encard_eq_eRank
      change B.ncard=M.eRank.toNat at E
      omega
  rw [fineTropicalCoefficient] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms transversal_euler_zero_if_bad_color_count
end KiwiLean.Speyer.Structure.Cells
