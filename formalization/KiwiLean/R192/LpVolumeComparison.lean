import KiwiLean.R192.LpCoordinateSphere
import KiwiLean.R192.SphereStrictEquality
import KiwiLean.R192.LinearImageVolumeEquality

/-!
# R192: the sharp lower bound for actual real Lp subspaces

An arbitrary real Lp subspace with chosen linear coordinates has
exactly the closed body supplied by its finite, spanning directional
measure. The spherical volume comparison therefore applies to the
literal unit ball and its signed polar. The rigidity statement
characterizes equality by an actual invertible linear image of the
coordinate p-ball.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KiwiLean.R192.LpVolumeComparison

open GaussianLaplaceMixture AtomicClosedPolarVolume LpCoordinateSphere
open SphereVolumeLimit SphereVolumeComparison CoordinateBallVolume
open SphereStrictEquality SpanningLineEquality LinearImageVolumeEquality

noncomputable section

variable {n : ℕ} [Nonempty (Fin n)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}

/-- Sharp lower bound for any injective linear coordinate map into an
actual real Lp space. There is no restriction on the underlying
measure space. -/
theorem lpUnitBody_ge_coordinate
    (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ)
    (inj : Function.Injective T) (hp : 1 < p) (hp₂ : p < 2) :
    volume (coordinateUnitBall n (p : ℝ)) *
        volume (coordinateUnitBall n ((p : ℝ) / ((p : ℝ) - 1))) ≤
      volume (lpUnitBody T) * volume (signedPolar (lpUnitBody T)) := by
  let ν := lpCoordinateDirections T
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have _ : IsFiniteMeasure ν := lpCoordinateDirections_finite T hp₀.ne'
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp₂' : (p : ℝ) < 2 := by exact_mod_cast hp₂
  have lo := sphereVolumeProduct_ge_coordinate ν hp' hp₂' (lpCoordinateDirections_spanning T hp.le inj)
  rw [lpUnitBody_eq_sphereBody T hp₀]
  exact lo

/-- The same statement for a named Mathlib Lp subspace with any
choice of linear coordinates. -/
theorem lpSubspaceUnitBody_ge_coordinate
    (V : Submodule ℝ (Lp ℝ (p : ℝ≥0∞) μ)) (coordinate : Euclidean n ≃ₗ[ℝ] V)
    (hp : 1 < p) (hp₂ : p < 2) :
    let K : Set (Euclidean n) := {x | ‖((coordinate x : V) : Lp ℝ (p : ℝ≥0∞) μ)‖ ≤ 1}
    volume (coordinateUnitBall n (p : ℝ)) *
        volume (coordinateUnitBall n ((p : ℝ) / ((p : ℝ) - 1))) ≤
      volume K * volume (signedPolar K) := by
  let T := V.subtype.comp coordinate.toLinearMap
  exact lpUnitBody_ge_coordinate T (V.subtype_injective.comp coordinate.injective) hp hp₂


/-- Equality for the actual Lp coordinate body is precisely the
invertible-linear-image case. The reverse implication computes the
volume product of that image directly, without assuming uniqueness
of the representing directional measure. -/
theorem lpUnitBody_eq_benchmark_iff
    (T : Euclidean n →ₗ[ℝ] Lp ℝ (p : ℝ≥0∞) μ)
    (inj : Function.Injective T) (hp : 1 < p) (hp₂ : p < 2) :
    volume (lpUnitBody T) * volume (signedPolar (lpUnitBody T)) =
        volume (coordinateUnitBall n (p : ℝ)) *
          volume (coordinateUnitBall n ((p : ℝ) / ((p : ℝ) - 1))) ↔
      ∃ e : Euclidean n ≃ₗ[ℝ] Euclidean n, lpUnitBody T = e '' coordinateBody n (p : ℝ) := by
  let ν := lpCoordinateDirections T
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have _ : IsFiniteMeasure ν := lpCoordinateDirections_finite T hp₀.ne'
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp₂' : (p : ℝ) < 2 := by exact_mod_cast hp₂
  have span := lpCoordinateDirections_spanning T hp.le inj
  have body := lpUnitBody_eq_sphereBody T hp₀
  constructor
  · intro eq
    have sphereEq : sphereVolumeProduct ν (p : ℝ) =
        volume (coordinateUnitBall n (p : ℝ)) *
          volume (coordinateUnitBall n ((p : ℝ) / ((p : ℝ) - 1))) := by
      unfold sphereVolumeProduct
      rw [← body]
      exact eq
    have cover := (sphereVolumeProduct_eq_iff_covered ν hp' hp₂' span).mp sphereEq
    obtain ⟨e, image⟩ := sphereBody_image_of_lines ν (zero_lt_one.trans hp') span cover
    exact ⟨e, body.trans image⟩
  · rintro ⟨e, image⟩
    rw [image, volume_product_image_coordinateBody hp' e, coordinate_unitBall_product hp']

/-- Literal equality characterization for a named subspace in
arbitrary linear coordinates. -/
theorem lpSubspaceUnitBody_eq_benchmark_iff
    (V : Submodule ℝ (Lp ℝ (p : ℝ≥0∞) μ)) (coordinate : Euclidean n ≃ₗ[ℝ] V)
    (hp : 1 < p) (hp₂ : p < 2) :
    let K : Set (Euclidean n) := {x | ‖((coordinate x : V) : Lp ℝ (p : ℝ≥0∞) μ)‖ ≤ 1}
    volume K * volume (signedPolar K) =
        volume (coordinateUnitBall n (p : ℝ)) *
          volume (coordinateUnitBall n ((p : ℝ) / ((p : ℝ) - 1))) ↔
      ∃ e : Euclidean n ≃ₗ[ℝ] Euclidean n, K = e '' coordinateBody n (p : ℝ) := by
  let T := V.subtype.comp coordinate.toLinearMap
  exact lpUnitBody_eq_benchmark_iff T (V.subtype_injective.comp coordinate.injective) hp hp₂

end
end KiwiLean.R192.LpVolumeComparison
