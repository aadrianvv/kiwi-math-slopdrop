import KiwiLean.R192.WeightedDirectionCoordinates
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# R192 §5: every actual finite-dimensional real Lp coordinate map

Read the images of the Euclidean basis in Mathlib's real Lp. Their
chosen measurable representatives form a finite-dimensional field.
The Lp norm's exact integral formula is the original power gauge
of the weighted spherical measure. Injectivity supplies spanning.
-/

set_option autoImplicit false

open MeasureTheory Set Matrix
open scoped ENNReal NNReal InnerProductSpace

namespace KiwiLean.R192.LpCoordinateSphere

open GaussianLaplaceMixture StablePrimalVolume SphereGaugeApproximation
open SphericalPowerMeasure WeightedDirectionCoordinates

noncomputable section

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}

/-- Representatives of the basis functions, assembled in Euclidean
coordinates. No finiteness of the base measure space is required. -/
def lpCoordinateField (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (ω : Ω) : Euclidean n :=
  WithLp.toLp 2 (fun i => T (EuclideanSpace.basisFun (Fin n) ℝ i) ω)

theorem measurable_lpCoordinateField (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) :
    Measurable (lpCoordinateField T) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
    (Measurable.of_eval fun i => (Lp.stronglyMeasurable (T (EuclideanSpace.basisFun (Fin n) ℝ i))).measurable)

theorem memLp_lpCoordinateField (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) :
    MemLp (lpCoordinateField T) (p : ℝ≥0∞) μ :=
  MemLp.of_eval_piLp (fun i => Lp.memLp (T (EuclideanSpace.basisFun (Fin n) ℝ i)))

theorem lpCoordinateField_radial_finite (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (hp : p ≠ 0) :
    (∫⁻ ω, radialWeight (p : ℝ) (lpCoordinateField T ω) ∂μ) ≠ ∞ := by
  have mem := memLp_lpCoordinateField T
  simp only [radialWeight, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.coe_nonneg,
    ofReal_norm]
  rw [← eLpNorm_nnreal_pow_eq_lintegral hp mem.aestronglyMeasurable]
  exact ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg mem.eLpNorm_lt_top.ne

/-- Linearity on the actual Lp classes identifies the arbitrary test
vector with the scalar product against the field almost everywhere.
The exceptional set is not required to be uniform over all tests. -/
theorem lpCoordinateField_inner_ae (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (x : Euclidean n) :
    ∀ᵐ ω ∂μ, ⟪lpCoordinateField T ω, x⟫_ℝ = T x ω := by
  let g (i : Fin n) := x i • T (EuclideanSpace.basisFun (Fin n) ℝ i)
  have expand : (∑ i, g i) = T x := by
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, g] using
      congrArg T ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x)
  have sumAE := Lp.coeFn_fun_finsetSum Finset.univ g
  rw [expand] at sumAE
  have terms : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      g i ω = x i * T (EuclideanSpace.basisFun (Fin n) ℝ i) ω :=
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (x i) (T (EuclideanSpace.basisFun (Fin n) ℝ i)))
  filter_upwards [sumAE, terms] with ω sumAt termsAt
  rw [sumAt, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (termsAt i).symm

/-- The exact norm-power identity for an Lp coordinate map. -/
theorem lpCoordinateField_power (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (hp : p ≠ 0)
    (x : Euclidean n) :
    ENNReal.ofReal (‖T x‖ ^ (p : ℝ)) =
      ∫⁻ ω, ENNReal.ofReal (|⟪lpCoordinateField T ω, x⟫_ℝ| ^ (p : ℝ)) ∂μ := by
  rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg p.coe_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_nnreal_pow_eq_lintegral hp (Lp.aestronglyMeasurable (T x))]
  apply lintegral_congr_ae
  filter_upwards [lpCoordinateField_inner_ae T x] with ω h
  rw [h, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.coe_nonneg]

/-- The sphere measure of the actual Lp classes. -/
def lpCoordinateDirections (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) :
    Measure (Directions n) :=
  weightedDirections (p : ℝ) (lpCoordinateField T) μ

theorem lpCoordinateDirections_finite (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (hp : p ≠ 0) :
    IsFiniteMeasure (lpCoordinateDirections T) :=
  weightedDirections_finite μ (measurable_lpCoordinateField T) (lpCoordinateField_radial_finite T hp)

theorem lpCoordinateDirections_gauge (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (hp : 0 < p)
    (x : Euclidean n) :
    directionGauge (lpCoordinateDirections T) (p : ℝ) x = ‖T x‖ ^ (p : ℝ) := by
  have eq :=
    (weightedDirections_gauge μ (measurable_lpCoordinateField T) (NNReal.coe_pos.mpr hp)
      (lpCoordinateField_radial_finite T hp.ne') x).trans (lpCoordinateField_power T hp.ne' x).symm
  have a : 0 ≤ directionGauge (lpCoordinateDirections T) (p : ℝ) x := directionGauge_nonneg _ _ _
  have b : 0 ≤ ‖T x‖ ^ (p : ℝ) :=
    Real.rpow_nonneg (show 0 ≤ ‖T x‖ from ENNReal.toReal_nonneg) _
  change ENNReal.ofReal (directionGauge (lpCoordinateDirections T) (p : ℝ) x) =
    ENNReal.ofReal (‖T x‖ ^ (p : ℝ)) at eq
  have h := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_ofReal a, ENNReal.toReal_ofReal b] at h
  exact h

/-- For an injective coordinate map, a positive Lp norm forces an
actual spanning directional support. -/
theorem lpCoordinateDirections_spanning (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ)
    (hp : 1 ≤ p) (inj : Function.Injective T) :
    Submodule.span ℝ (Subtype.val '' (lpCoordinateDirections T).support) = ⊤ := by
  let _ : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  apply spans_of_directionGauge_positive (lpCoordinateDirections T) (NNReal.coe_pos.mpr hp₀)
  intro x hx
  rw [lpCoordinateDirections_gauge T hp₀]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (fun h => hx (inj (h.trans (map_zero T).symm)))) _

/-- The closed unit ball of an actual Lp subspace in linear coordinates. -/
def lpUnitBody (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) : Set (Euclidean n) :=
  {x | ‖T x‖ ≤ 1}

theorem lpUnitBody_eq_sphereBody (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ) (hp : 0 < p) :
    lpUnitBody T = sphereBody (lpCoordinateDirections T) (p : ℝ) := by
  ext x
  change ‖T x‖ ≤ 1 ↔ directionGauge (lpCoordinateDirections T) (p : ℝ) x ≤ 1
  rw [lpCoordinateDirections_gauge T hp]
  have cmp := Real.rpow_le_rpow_iff (show 0 ≤ ‖T x‖ from ENNReal.toReal_nonneg) zero_le_one
    (NNReal.coe_pos.mpr hp)
  rw [Real.one_rpow] at cmp
  exact cmp.symm

end
end KiwiLean.R192.LpCoordinateSphere
