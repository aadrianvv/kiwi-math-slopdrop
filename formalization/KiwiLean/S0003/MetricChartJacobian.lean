import KiwiLean.S0003.MetricChartVolume
import Mathlib.Analysis.InnerProductSpace.NormDet
/-! An actual Jacobian comparison, independent of coordinates and
orientations. The Jacobian is Mathlib's geometric norm determinant,
whose square is the Gram determinant. No spectral decomposition, chosen
basis, or postulated density bounds are needed; the proof prices the
image of one genuine positive-volume ball in both directions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ENNReal NNReal
variable {E V:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem differential_jacobian_bounds (A:E→L[ℝ]V) (B:V→L[ℝ]E) (left:Function.LeftInverse B A)
    {K L:ℝ≥0} (fwd:‖A‖₊≤K) (back:‖B‖₊≤L):
    let d:=Module.finrank ℝ E
    let J:=ENNReal.ofReal A.toLinearMap.normDet
    J≤(K:ℝ≥0∞)^d ∧ 1≤(L:ℝ≥0∞)^d*J:=by
  let : MeasurableSpace E:=borel E
  let : BorelSpace E:=⟨rfl⟩
  let : MeasurableSpace V:=borel V
  let : BorelSpace V:=⟨rfl⟩
  let C:=ball (0:E) 1
  let d:=Module.finrank ℝ E
  let J:=ENNReal.ofReal A.toLinearMap.normDet
  have pos:(volume:Measure E) C≠0:=(Metric.measure_ball_pos _ _ (by norm_num : (0:ℝ)<1)).ne'
  have fin:(volume:Measure E) C≠⊤:=measure_ball_ne_top
  have id: B '' (A '' C)=C:=by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      simpa only [left z] using hz
    · intro hx
      exact ⟨A x,⟨x,hx,rfl⟩,left x⟩
  have price:μHE[d] (A '' C)=J*volume C:=
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume C
  have base:μHE[d] C=volume C:=by rw [show d=Module.finrank ℝ E from rfl,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have F:=normalized_image_price (C:=C) d ((A.lipschitzWith.weaken fwd).lipschitzOnWith)
  have R:=normalized_image_price (C:=A '' C) d ((B.lipschitzWith.weaken back).lipschitzOnWith)
  rw [price,base] at F
  rw [id,base,price] at R
  change J≤(K:ℝ≥0∞)^d ∧ 1≤(L:ℝ≥0∞)^d*J
  refine ⟨(ENNReal.mul_le_mul_iff_left pos fin).1 F,(ENNReal.mul_le_mul_iff_left pos fin).1 ?_⟩
  simpa only [one_mul,mul_assoc] using R

#print axioms differential_jacobian_bounds
end KiwiLean.S0003
