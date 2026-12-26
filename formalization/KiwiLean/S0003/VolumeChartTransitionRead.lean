import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
/-! Change of Riemannian volume under an actual, possibly nonorthogonal
transition map. The target differential lands in the same tangent fiber
at each point; no invariant determinant or globally measurable density
is postulated for the price of an overlapped compact patch. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem gram_transition_factor {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T:E→L[ℝ]E) (A:E→L[ℝ]V):
    ENNReal.ofReal (A ∘L T).toLinearMap.normDet=
      ENNReal.ofReal |T.det| * ENNReal.ofReal A.toLinearMap.normDet:=by
  change ENNReal.ofReal (A.toLinearMap ∘ₗ T.toLinearMap).normDet=_
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl,LinearMap.normDet_eq_abs_det]
  simpa only [ENNReal.ofReal_mul A.toLinearMap.normDet_nonneg] using
    mul_comm (ENNReal.ofReal A.toLinearMap.normDet) (ENNReal.ofReal |T.det|)

theorem weighted_overlap_read (μ:Measure E) [μ.IsAddHaarMeasure] {s:Set E}
    (hs:MeasurableSet s) (t:E→E) (T:E→E→L[ℝ]E)
    (diff:∀x∈s,HasFDerivWithinAt t (T x) s x) (inj:InjOn t s)
    (J₁ J₂:E→ℝ≥0∞) (point:∀x∈s,J₁ x=ENNReal.ofReal |(T x).det| * J₂ (t x)):
    ∫⁻x in t '' s,J₂ x ∂μ=∫⁻x in s,J₁ x ∂μ:=by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs diff inj]
  exact setLIntegral_congr_fun hs (fun x hx=>(point x hx).symm)

#print axioms gram_transition_factor
#print axioms weighted_overlap_read
end KiwiLean.S0003
