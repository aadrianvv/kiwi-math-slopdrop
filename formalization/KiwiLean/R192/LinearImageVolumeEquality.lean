import KiwiLean.R192.AtomicClosedPolarVolume
import KiwiLean.R192.CoordinateBallVolume
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# R192 §5: linear images of the actual coordinate body attain equality

The signed polar of a linear image is the preimage under the
adjoint. In orthonormal coordinates adjunction is transposition,
so the two Lebesgue scaling factors cancel exactly. The polar
of the coordinate p-ball is the actual q-ball: Hölder gives one
inclusion, and the finite sharp Hölder maximizer gives the other.
-/

set_option autoImplicit false

namespace KiwiLean.R192.LinearImageVolumeEquality

open MeasureTheory Matrix Set
open R192.AtomicClosedPolarVolume R192.CoordinateBallVolume
open scoped BigOperators ENNReal NNReal InnerProductSpace

noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The literal closed coordinate p-ball in the Euclidean
coordinates of the actual volume and polar APIs. -/
def coordinateBody (n : ℕ) (p : ℝ) : Set (Vec n) :=
  {x | coordinateGauge p (WithLp.ofLp x) ≤ 1}

private theorem inner_coordinates (x y : Vec n) :
    ⟪x,y⟫_ℝ = ∑ i, (WithLp.ofLp x) i * (WithLp.ofLp y) i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- Both inclusions identify the actual signed polar, not merely
its support-function upper bound. -/
theorem signedPolar_coordinateBody {p : ℝ} (hp : 1 < p) :
    signedPolar (coordinateBody n p) = coordinateBody n (p / (p - 1)) := by
  let q := p / (p - 1)
  have conjugate : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  ext y
  change (∀ x ∈ coordinateBody n p, ⟪x,y⟫_ℝ ≤ 1) ↔
    coordinateGauge q (WithLp.ofLp y) ≤ 1
  constructor
  · intro polar
    let f (i : Fin n) : ℝ≥0 := ⟨|(WithLp.ofLp y) i|, abs_nonneg _⟩
    obtain ⟨g, gBall, choosesMax⟩ := (NNReal.isGreatest_Lp Finset.univ f conjugate.symm).1
    change ∑ i, g i ^ p ≤ 1 at gBall
    change (∑ i, f i * g i) = ((∑ i, f i ^ q) ^ (1 / q)) at choosesMax
    let z (i : Fin n) : ℝ := if 0 ≤ (WithLp.ofLp y) i then (g i : ℝ) else -(g i : ℝ)
    let x := WithLp.toLp 2 z
    have absx (i : Fin n) : |(WithLp.ofLp x) i| = (g i : ℝ) := by
      change |if 0 ≤ (WithLp.ofLp y) i then (g i : ℝ) else -(g i : ℝ)| = _
      split_ifs <;> simp
    have signed (i : Fin n) :
        (WithLp.ofLp x) i * (WithLp.ofLp y) i = (f i : ℝ) * (g i : ℝ) := by
      change (if 0 ≤ (WithLp.ofLp y) i then (g i : ℝ) else -(g i : ℝ)) * (WithLp.ofLp y) i =
        |(WithLp.ofLp y) i| * (g i : ℝ)
      by_cases h : 0 ≤ (WithLp.ofLp y) i
      · rw [ite_eq_left h, abs_of_nonneg h, mul_comm]
      · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
        ring
    have xBall : x ∈ coordinateBody n p := by
      change (∑ i, |(WithLp.ofLp x) i| ^ p) ≤ 1
      simp_rw [absx]
      exact_mod_cast gBall
    have maxReal : (∑ i, (f i : ℝ) * (g i : ℝ)) =
        (coordinateGauge q (WithLp.ofLp y)) ^ (1/q) := by
      have eq := congrArg (fun t : ℝ≥0 => (t : ℝ)) choosesMax
      push_cast at eq
      change (∑ i, (f i : ℝ) * (g i : ℝ)) =
        (coordinateGauge q (WithLp.ofLp y)) ^ (1/q) at eq
      exact eq
    have upper := polar x xBall
    rw [inner_coordinates] at upper
    simp_rw [signed] at upper
    rw [maxReal] at upper
    exact (Real.rpow_le_rpow_iff (coordinateGauge_nonneg q (WithLp.ofLp y)) zero_le_one
      conjugate.symm.one_div_pos).1 (by simpa only [Real.one_rpow] using upper)
  · intro yBall x hx
    change coordinateGauge p (WithLp.ofLp x) ≤ 1 at hx
    have hp1 : (coordinateGauge p (WithLp.ofLp x)) ^ (1/p) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow
        (coordinateGauge_nonneg p (WithLp.ofLp x)) hx conjugate.one_div_pos.le
    have hq1 : (coordinateGauge q (WithLp.ofLp y)) ^ (1/q) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow
        (coordinateGauge_nonneg q (WithLp.ofLp y)) yBall conjugate.symm.one_div_pos.le
    have hq0 : 0 ≤ (coordinateGauge q (WithLp.ofLp y)) ^ (1/q) :=
      Real.rpow_nonneg (coordinateGauge_nonneg q (WithLp.ofLp y)) _
    rw [inner_coordinates]
    exact (Real.inner_le_Lp_mul_Lq Finset.univ (WithLp.ofLp x) (WithLp.ofLp y) conjugate).trans
      ((mul_le_mul_of_nonneg_right hp1 hq0).trans (by simpa only [one_mul] using hq1))

/-- The literal inner-product polar obeys the inverse-adjoint
change of variables. No convexity or closedness is needed. -/
theorem signedPolar_linear_image (e : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n)) :
    signedPolar (e '' K) = LinearMap.adjoint e.toLinearMap ⁻¹' signedPolar K := by
  ext y
  change (∀ x ∈ e '' K, ⟪x,y⟫_ℝ ≤ 1) ↔
    ∀ x ∈ K, ⟪x,LinearMap.adjoint e.toLinearMap y⟫_ℝ ≤ 1
  simp only [LinearMap.adjoint_inner_right]
  constructor
  · intro polar x hx
    exact polar (e x) ⟨x,hx,rfl⟩
  · rintro polar _ ⟨x,hx,rfl⟩
    exact polar x hx

private theorem det_real_adjoint (F : Vec n →ₗ[ℝ] Vec n) :
    LinearMap.det (LinearMap.adjoint F) = LinearMap.det F := by
  let B := stdOrthonormalBasis ℝ (Vec n)
  rw [← LinearMap.det_toMatrix B.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]

/-- Actual Lebesgue volume product is invariant under the
invertible real linear map: the two determinant factors cancel. -/
theorem volume_product_linear_image (e : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n)) :
    volume (e '' K) * volume (signedPolar (e '' K)) = volume K * volume (signedPolar K) := by
  have nonzero : LinearMap.det e.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' e).ne_zero
  have dne : LinearMap.det (LinearMap.adjoint e.toLinearMap) ≠ 0 :=
    (det_real_adjoint e.toLinearMap).symm ▸ nonzero
  have left : volume (e '' K) = ENNReal.ofReal |LinearMap.det e.toLinearMap| * volume K :=
    Measure.addHaar_image_linearMap volume e.toLinearMap K
  rw [left, signedPolar_linear_image, Measure.addHaar_preimage_linearMap volume dne, det_real_adjoint,
    abs_inv, mul_mul_mul_comm, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_inv_cancel₀ (abs_ne_zero.mpr nonzero), ENNReal.ofReal_one, one_mul]

theorem volume_coordinateBody {p : ℝ} (hp : 0 < p) :
    volume (coordinateBody n p) = volume (coordinateUnitBall n p) := by
  change volume (WithLp.ofLp ⁻¹' coordinateUnitBall n p) = _
  have b : MeasurableSet (coordinateUnitBall n p) :=
    measurableSet_le (coordinateGauge_measurable hp) measurable_const
  exact (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage b.nullMeasurableSet

theorem volume_product_coordinateBody {p : ℝ} (hp : 1 < p) :
    volume (coordinateBody n p) * volume (signedPolar (coordinateBody n p)) =
      ENNReal.ofReal (reflectionBenchmark n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have qpos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  rw [signedPolar_coordinateBody hp, volume_coordinateBody hp0, volume_coordinateBody qpos]
  exact coordinate_unitBall_product hp

/-- Every genuine invertible linear image of the actual p-ball
attains the exact coordinate benchmark. -/
theorem volume_product_image_coordinateBody {p : ℝ} (hp : 1 < p) (e : Vec n ≃ₗ[ℝ] Vec n) :
    volume (e '' coordinateBody n p) * volume (signedPolar (e '' coordinateBody n p)) =
      ENNReal.ofReal (reflectionBenchmark n p) := by
  rw [volume_product_linear_image, volume_product_coordinateBody hp]

end
end KiwiLean.R192.LinearImageVolumeEquality
