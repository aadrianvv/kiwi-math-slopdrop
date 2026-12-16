import KiwiLean.R192.LineSupportBasis
import KiwiLean.R192.LinearImageVolumeEquality
import KiwiLean.R192.SphereGaugeApproximation

/-!
# R192 §5: actual spanning direction measures on n lines

The measure of each unoriented basis line is strictly positive.
Its contribution is the absolute p-power of one real linear
functional times that mass. Absorbing the p-th roots of the
masses gives an invertible linear analysis map and identifies
the actual integral-gauge body with a linear image of the
actual coordinate p-ball. It therefore attains the benchmark.
-/

set_option autoImplicit false

namespace KiwiLean.R192.SpanningLineEquality

open MeasureTheory Matrix Module Set
open R192.StrictGeometricPair R192.LineSupportBasis R192.LinearImageVolumeEquality
open R192.SphereGaugeApproximation R192.StablePrimalVolume
open R192.CoordinateBallVolume R192.AtomicClosedPolarVolume
open scoped BigOperators ENNReal MatrixOrder InnerProductSpace

noncomputable section
variable {n : ℕ}

/-- Take the inner products against the unit basis directions after
absorbing the p-th roots of their actual positive masses. -/
def weightedAnalysis (b : Basis (Fin n) ℝ (Vec n)) (w : Fin n → ℝ) (p : ℝ) :
    Vec n →ₗ[ℝ] Vec n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi (fun i => (w i)^ (1/p) • (innerSL ℝ (b i)).toLinearMap))

theorem weightedAnalysis_coordinate (b : Basis (Fin n) ℝ (Vec n))
    (w : Fin n → ℝ) (p : ℝ) (x : Vec n) (i : Fin n) :
    (WithLp.ofLp (weightedAnalysis b w p x)) i = (w i)^ (1/p) * ⟪b i, x⟫_ℝ := rfl

private theorem weightedAnalysis_injective (b : Basis (Fin n) ℝ (Vec n))
    (w : Fin n → ℝ) (p : ℝ) (positive : ∀ i, 0 < w i) :
    Function.Injective (weightedAnalysis b w p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x zero
  have innerZero (i : Fin n) : ⟪b i, x⟫_ℝ = 0 := by
    have coord := congrArg (fun y : Vec n => (WithLp.ofLp y) i) zero
    change (WithLp.ofLp (weightedAnalysis b w p x)) i = 0 at coord
    rw [weightedAnalysis_coordinate] at coord
    exact (mul_eq_zero.mp coord).resolve_left (Real.rpow_pos_of_pos (positive i) _).ne'
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪x,x⟫_ℝ = ⟪∑ i, (b.repr x) i • b i, x⟫_ℝ :=
      congrArg (fun y : Vec n => ⟪y,x⟫_ℝ) (b.sum_repr x).symm
    _ = 0 := by simp only [sum_inner, real_inner_smul_left, innerZero, mul_zero, Finset.sum_const_zero]

/-- The weighted analysis map is an endomorphism of a finite
dimension and has zero kernel, hence is a true equivalence. -/
def weightedAnalysisEquiv (b : Basis (Fin n) ℝ (Vec n))
    (w : Fin n → ℝ) (p : ℝ) (positive : ∀ i, 0 < w i) : Vec n ≃ₗ[ℝ] Vec n :=
  LinearEquiv.ofInjectiveEndo (weightedAnalysis b w p) (weightedAnalysis_injective b w p positive)

theorem coordinateGauge_weightedAnalysis (b : Basis (Fin n) ℝ (Vec n))
    (w : Fin n → ℝ) {p : ℝ} (hp : 0 < p) (positive : ∀ i, 0 < w i) (x : Vec n) :
    coordinateGauge p (WithLp.ofLp (weightedAnalysisEquiv b w p positive x)) =
      ∑ i, w i * |⟪b i, x⟫_ℝ| ^ p := by
  unfold coordinateGauge
  apply Finset.sum_congr rfl
  intro i _
  change |(WithLp.ofLp (weightedAnalysis b w p x)) i| ^ p = _
  have axisPositive : 0 < w i ^ (1/p) := Real.rpow_pos_of_pos (positive i) _
  have inv : 1 / p * p = 1 := by field_simp
  rw [weightedAnalysis_coordinate, abs_mul, abs_of_pos axisPositive,
    Real.mul_rpow axisPositive.le (abs_nonneg _), ← Real.rpow_mul (positive i).le, inv, Real.rpow_one]

private theorem continuous_directionVector : Continuous (directionVector (n := n)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  exact e.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val

private theorem directionVector_inner (u : Directions n) (x : Vec n) :
    ⟪directionVector u, x⟫_ℝ = WithLp.ofLp x ⬝ᵥ u.val := by
  rw [PiLp.inner_apply]
  simp [directionVector, dotProduct, mul_comm]

/-- Exact shape theorem in the same sphere/body and measure
coordinates used in the general R192 limit. -/
theorem sphereBody_image_of_lines (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 0 < p)
    (spans : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (cover : CoveredByLines (Subtype.val '' ν.support) n) :
    ∃ e : Vec n ≃ₗ[ℝ] Vec n, sphereBody ν p = e '' coordinateBody n p := by
  let e₀ := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have image : e₀ '' (Subtype.val '' ν.support) = directionVector '' ν.support := by
    rw [Set.image_image]
    rfl
  have spanE : Submodule.span ℝ (directionVector '' ν.support) = ⊤ := by
    rw [← image]
    change Submodule.span ℝ (e₀.toLinearMap '' (Subtype.val '' ν.support)) = ⊤
    rw [← Submodule.map_span e₀.toLinearMap, spans, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e₀.surjective
  have coverE : CoveredByLines (directionVector '' ν.support) (finrank ℝ (Vec n)) := by
    rw [← image, finrank_euclideanSpace_fin]
    exact cover.image_linearEquiv e₀
  have basis : ∃ b : Basis (Fin n) ℝ (Vec n), (∀ i, ‖b i‖ = 1) ∧
      ∀ x ∈ directionVector '' ν.support, ∃ i, x ∈ ℝ ∙ b i := by
    have canonical := basis_of_spanning_line_cover (E := Vec n) spanE coverE
    have dimension : finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin
    rw [dimension] at canonical
    exact canonical
  obtain ⟨b, unit, carries⟩ := basis
  let w i := ν.real (lineSlice b directionVector i)
  have nonzero (u : Directions n) : directionVector u ≠ 0 := by
    intro h
    have q := norm_directionVector u
    simp [h] at q
  have weight (i : Fin n) : 0 < w i := ENNReal.toReal_pos
    (positive_line_mass b ν continuous_directionVector nonzero spanE carries i).ne'
    (measure_ne_top _ _)
  let e := weightedAnalysisEquiv b w p weight
  have gauge (x : Vec n) : directionGauge ν p x = coordinateGauge p (WithLp.ofLp (e x)) := by
    have expansion := integral_on_basis_lines b ν continuous_directionVector norm_directionVector unit carries p x
    simpa only [e, coordinateGauge_weightedAnalysis b w hp weight, directionGauge, directionVector_inner, w] using
      expansion
  refine ⟨e.symm, ?_⟩
  ext x
  change directionGauge ν p x ≤ 1 ↔ x ∈ e.symm '' coordinateBody n p
  rw [gauge x]
  constructor
  · intro hx
    exact ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    rw [e.apply_symm_apply]
    exact hy

/-- Exact equality (not just existence of a comparison
constant) for the actual line-supported sphere body. -/
theorem sphereBody_volume_equality_of_lines (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 1 < p)
    (spans : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (cover : CoveredByLines (Subtype.val '' ν.support) n) :
    volume (sphereBody ν p) * volume (signedPolar (sphereBody ν p)) =
      ENNReal.ofReal (reflectionBenchmark n p) := by
  obtain ⟨e, image⟩ := sphereBody_image_of_lines ν (zero_lt_one.trans hp) spans cover
  rw [image]
  exact volume_product_image_coordinateBody hp e

end
end KiwiLean.R192.SpanningLineEquality
