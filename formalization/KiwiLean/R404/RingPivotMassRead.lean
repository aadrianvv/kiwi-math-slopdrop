import KiwiLean.R404.Dec23GPSAtomicPivotalMean
/-! The ACTUAL total mass of a finite GPS mask equals its number of marked
sites times the deterministic per-site normalization, even for dependent marks. -/
noncomputable section
namespace KiwiLean.R404.GPSBump
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction Classical
variable {Z I Ω : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
theorem literal_pivots_mass (S : Finset I) (a : ℝ≥0) (z : I → Z) (A : I → Set Ω) (w : Ω) :
    ((pivots S a z A w).mass : ℝ) = (a:ℝ) * ((S.filter (fun i=> w ∈ A i)).card:ℝ) := by
  let μ := pivots S a z A w
  have E := evaluate_pivots (1:Z →ᵇ ℝ) S a z A w
  have H : evaluate (1:Z →ᵇ ℝ) μ = (μ.mass:ℝ) := by
    change (∫ _:Z, (1:ℝ) ∂(μ:Measure Z)) = _
    rw [integral_const,smul_eq_mul,mul_one]
    rfl
  change (μ.mass:ℝ) = _
  rw [←H,E]
  congr 1
  change (∑ i ∈ S, if w ∈ A i then (1:ℝ) else 0) = _
  rw [Finset.sum_boole]
#print axioms literal_pivots_mass
end KiwiLean.R404.GPSBump
