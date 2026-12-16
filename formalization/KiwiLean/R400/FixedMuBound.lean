import KiwiLean.R400.FixedMuComparison
import KiwiLean.R400.FixedMuBEParameter

/-! The fixed-count companion's strictly certified bound, with the
actual BE conformal identification kept explicit. -/

set_option autoImplicit false

namespace KiwiLean.R400.FixedMuBound

open FixedMuArithmetic FixedMuComparison FixedMuBEParameter UpperExtremal

/-- The numerical inequality of FIXED-COUNTS.md §6 follows from BE's
Dirichlet data and the parameter identification (8.3). The numerical
comparison itself, including control of the deleted ends, is proved. -/
theorem coveringParameter_lt_one_div_39_of_dirichlet {a omega : ℝ}
    {u : ℂ → ℝ} (data : InnerDirichletData u)
    (actualCenter : u ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 2 * omega)
    (ltHalf : omega < 1 / 2) (beParameter : a = slitParameter omega) :
    coveringParameter a < 1 / 39 := by
  have comparison := center_comparison data actualCenter
  have pos : 0 < omega := by linarith [centerValue_gt]
  rw [beParameter]
  exact coveringParameter_lt_of_comparison omega pos ltHalf comparison

end KiwiLean.R400.FixedMuBound
