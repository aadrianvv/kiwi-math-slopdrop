import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set

namespace KiwiLean.S0001

/-- The second-moment meeting bound, without a finite sample-space
    assumption. `L` vanishes off the meeting event. Integrating a completed
    square with deterministic coefficient `2*T` gives probability at least
    one half when the second moment is at most `2*T^2`. -/
theorem meeting_event_probability_of_two_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (L : Ω → ℝ) (A : Set Ω) (T : ℝ)
    (hT : 0 < T) (hA : MeasurableSet A)
    (hzero : ∀ ω ∉ A, L ω = 0)
    (hL : Integrable L μ) (hL2 : Integrable (fun ω => (L ω)^2) μ)
    (hm : ∫ ω, L ω ∂μ = T) (hs : ∫ ω, (L ω)^2 ∂μ ≤ 2*T^2) :
    1/2 ≤ μ.real A := by
  let I : Ω → ℝ := A.indicator (fun _ => 4*T^2)
  have hI : Integrable I μ := (integrable_const _).indicator hA
  have hineq : ∀ ω, 4*T*L ω ≤ (L ω)^2 + I ω := by
    intro ω
    by_cases hmem : ω ∈ A
    · simp [I, hmem]
      nlinarith [sq_nonneg (L ω-2*T)]
    · simp [I, hmem, hzero ω hmem]
  have hh := integral_mono (hL.const_mul (4*T)) (hL2.add hI) hineq
  change (∫ ω, 4*T*L ω ∂μ) ≤ ∫ ω, (L ω)^2 + I ω ∂μ at hh
  rw [integral_const_mul, integral_add hL2 hI, hm] at hh
  have heq : ∫ ω, I ω ∂μ = 4*T^2 * μ.real A := by
    unfold I
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
  rw [heq] at hh
  by_contra hn
  have hlt : μ.real A < 1/2 := lt_of_not_ge hn
  nlinarith [mul_lt_mul_of_pos_left hlt (show 0 < 4*T^2 by positivity)]

end KiwiLean.S0001
