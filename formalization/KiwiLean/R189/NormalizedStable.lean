import KiwiLean.R189.FactorDilation
import KiwiLean.R189.StableFactorFloors

/-!
# R189 small peels: unit covolumes throughout a normalized stable factor

The least-slope factor is not merely bounded below in its first
minimum. Every rational subplane has covolume at least α^rank
before the actual dilation by 1/α, and hence at least one after it.
The plane remains literally the same real subspace.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.StableMinima KiwiLean.R189.MinimumSlope KiwiLean.R189.PrimitiveSubplane
open KiwiLean.R189.StableFactorFloors KiwiLean.R189.FactorDilation KiwiLean.R189.PreimageCovolume

namespace KiwiLean.R189.NormalizedStable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact intrinsic unit floor on all saturated sublattices. -/
def PrimitiveUnitCovolume (L : Submodule ℤ E) : Prop :=
  ∀ P : PrimitivePlane L, 1 ≤ primitiveCovolume L P

/-- Taking the saturated intersection commutes with the scalar comap. -/
theorem latticeIn_normalized_eq (L : Submodule ℤ E)
    {α : ℝ} (positive : 0 < α) (S : Submodule ℝ E) :
    latticeIn (normalizedLattice L α positive) S =
      normalizedLattice (latticeIn L S) α positive := by
  ext x
  change α • (x : E) ∈ L ↔ ((α • x : S) : E) ∈ L
  rfl

/-- The same rational plane before normalization, using that every
scaled vector αx in its lattice generates the same real line as x. -/
def unnormalizePlane (L : Submodule ℤ E) {α : ℝ} (positive : 0 < α)
    (P : PrimitivePlane (normalizedLattice L α positive)) : PrimitivePlane L := by
  refine ⟨P.1, ?_⟩
  let S := P.1
  have inclusion : (latticeIn (normalizedLattice L α positive) S : Set S) ⊆
      Submodule.span ℝ (latticeIn L S : Set S) := by
    intro x hx
    rw [latticeIn_normalized_eq L positive S] at hx
    have hαx : α • x ∈ latticeIn L S := hx
    have scaled := Submodule.smul_mem (Submodule.span ℝ (latticeIn L S : Set S)) α⁻¹
      (Submodule.subset_span hαx)
    rwa [smul_smul, inv_mul_cancel₀ positive.ne', one_smul] at scaled
  apply top_unique
  rw [← P.2]
  exact Submodule.span_le.mpr inclusion

/-- The exact determinant change in each primitive subplane uses its
own dimension, not the ambient rank. -/
theorem normalized_primitive_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    {α : ℝ} (positive : 0 < α) (P : PrimitivePlane (normalizedLattice L α positive)) :
    primitiveCovolume (normalizedLattice L α positive) P =
      (α⁻¹) ^ finrank ℝ P.1 * primitiveCovolume L (unnormalizePlane L positive P) := by
  let S := P.1
  let Q := unnormalizePlane L positive P
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsZLattice ℝ (latticeIn L S) := ⟨Q.2⟩
  change ZLattice.covolume (latticeIn (normalizedLattice L α positive) S) volume =
    (α⁻¹) ^ finrank ℝ S * ZLattice.covolume (latticeIn L S) volume
  rw [latticeIn_normalized_eq]
  exact normalizedLattice_covolume (latticeIn L S) α positive

/-- The actual normalized factor selected by the stable filtration
satisfies the complete primitive unit-covolume floor. -/
theorem minimumSlope_normalized_primitive_unit (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R) :
    let α := normalizedSlope L P
    let positive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
    PrimitiveUnitCovolume (normalizedLattice (latticeIn L P.1) α positive) := by
  intro α positive
  let M := latticeIn L P.1
  let N := normalizedLattice M α positive
  intro Q
  by_cases zero : finrank ℝ Q.1 = 0
  · rw [primitiveCovolume_eq_one_of_rank_zero N Q zero]
  · have rankPositive : 0 < finrank ℝ Q.1 := Nat.pos_of_ne_zero zero
    let R := unnormalizePlane M positive Q
    have rPositive : 0 < finrank ℝ R.1 := rankPositive
    have bound : α ^ finrank ℝ Q.1 ≤ primitiveCovolume M R :=
      minimumSlope_pow_le_subplane_covolume L P R rPositive minimum
    rw [normalized_primitive_covolume M positive Q]
    change 1 ≤ (α⁻¹) ^ finrank ℝ Q.1 * primitiveCovolume M R
    calc
      _ = (α⁻¹) ^ finrank ℝ Q.1 * α ^ finrank ℝ Q.1 := by
        rw [← mul_pow, inv_mul_cancel₀ positive.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (pow_nonneg (inv_nonneg.mpr positive.le) _)

/-- The actual Euclidean covolume of the whole normalized positive-rank
factor is one. -/
theorem minimumSlope_normalized_covolume_one (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (pPositive : 0 < finrank ℝ P.1) :
    let α := normalizedSlope L P
    let positive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
    borelCovolume (normalizedLattice (latticeIn L P.1) α positive) = 1 := by
  intro α positive
  let M := latticeIn L P.1
  let : MeasurableSpace P.1 := borel P.1
  let : BorelSpace P.1 := ⟨rfl⟩
  change ZLattice.covolume (normalizedLattice M α positive) volume = _
  rw [normalizedLattice_covolume]
  change (α⁻¹) ^ finrank ℝ P.1 * primitiveCovolume L P = _
  rw [← normalizedSlope_pow_eq_covolume L P pPositive]
  change (α⁻¹) ^ finrank ℝ P.1 * α ^ finrank ℝ P.1 = 1
  rw [← mul_pow, inv_mul_cancel₀ positive.ne', one_pow]

end KiwiLean.R189.NormalizedStable
