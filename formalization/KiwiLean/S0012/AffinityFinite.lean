import KiwiLean.S0012.DimensionCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Deterministic last step of the finite-power-moment strict dimension drop.
All dimension assertions concern genuine Hausdorff dimension of Borel sets. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
noncomputable section

/-- Sqrt affinity controls the mass of indices having a small density ratio. -/
theorem lowMass_le_affinity {ι : Type*} (I : Finset ι) (m u : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (_hu : ∀ i, 0 ≤ u i) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hsmall : ∀ i∈I, m i ≤ a) (hlarge : ∀ i∈I, b ≤ u i) :
    ∑ i∈I, m i ≤ Real.sqrt (a/b) * ∑ i∈I, Real.sqrt (m i * u i) := by
  have hratio (i : ι) (hi : i∈I) : m i ≤ (a/b)*u i := by
    calc m i ≤ a := hsmall i hi
         _ = (a/b)*b := by field_simp
         _ ≤ (a/b)*u i := mul_le_mul_of_nonneg_left (hlarge i hi) (div_nonneg ha hb.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have H := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hratio i hi) (hm i))
  rw [← sq,Real.sqrt_sq (hm i)] at H
  convert H using 1
  rw [← Real.sqrt_mul (div_nonneg ha hb.le)]
  congr 1
  ring

#print axioms lowMass_le_affinity
end
end KiwiLean.S0012
