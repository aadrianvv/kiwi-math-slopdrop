import KiwiLean.R007.FiniteBlockPrice
import KiwiLean.R007.CentralShellFromUnit
/-! A Gaussian shell is the *union* of left and right interval pieces.
Two uniform single-interval supports and positive association yield p²,
uniformly in their position and even when the two pieces meet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law
theorem central_shell_support : ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ {T : ℝ}, 1≤T →
    ∀ {ι : Type} [Countable ι] (t : ι → ℝ) (s : ℝ) (j : ℕ), (∀ i, t i∈Icc 0 T) →
      (∀ i, ⌊|t i-s|⌋₊=j) → p ≤ P.real {w | ∀ i, J (interior T (t i)) w ≤ -1} := by
  obtain ⟨p,hp,h1,H⟩ := uniform_unit_support law
  refine ⟨p*p,mul_pos hp hp,by simpa only [one_mul] using mul_le_mul h1 h1 hp.le zero_le_one,?_⟩
  intro T hT ι _ t s j ht hj
  exact center_shell_from_unit hT hp (fun v=>⇑(J (interior T v))) (eval_process law (interior T))
    (fun _=>eval_meas J _) (fun _=>eval_mean law _) (finite_covariance_nonnegative law T)
    (by intro a ha hb κ inst x hx; exact H ha hb x hx) t s j ht hj
#print axioms central_shell_support
end KiwiLean.R007.Gaussian
