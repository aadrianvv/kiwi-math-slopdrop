import KiwiLean.S0003.TailEnvelope
import Mathlib.MeasureTheory.Measure.Real

/-! The half-window left tail suffices on the full support of the centered time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

namespace Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma left_window {X : Ω → ℝ} {a D B L C K p : ℝ} (hd : 0 < D)
    (hc : 0 ≤ C) (hp : 0 < p) (hL : 0 < L) (size : B ≤ D * L)
    (nonneg : ∀ᵐ w ∂P, -B ≤ X w)
    (tail : ∀ t > 0, t ≤ B / 2 →
      P.real {w | X w ≤ -t} ≤ C * exp (-(a*t)) + K * L ^ (-(p*2))) :
    ∀ s > 0, P.real {w | X w ≤ -s} ≤
      max C (K * D ^ (p*2)) * exp (-(a/2*s)) +
      max C (K * D ^ (p*2)) * s ^ (-(p*2)) := by
  intro s hs
  rcases le_or_gt s B with h|h
  · have hs' : 0 < s / 2 := by positivity
    have H := tail (s/2) hs' (by linarith)
    rw [show a * (s / 2) = a / 2 * s by ring] at H
    refine le_trans (measureReal_mono (show {w | X w ≤ -s} ⊆ {w | X w ≤ -(s/2)} from
      fun w (e : X w ≤ -s) => e.trans (show -s ≤ -(s/2) by linarith))) (H.trans ?_)
    apply add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    have q : K * L ^ (-(p*2)) = (K * D ^ (p*2)) * (D * L) ^ (-(p*2)) := by
      rw [Real.mul_rpow hd.le hL.le, Real.rpow_neg hd.le]
      have : D ^ (p*2) ≠ 0 := by positivity
      field_simp
    rw [q]
    exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_nonpos hs (h.trans size) (by linarith)) (by positivity)
      (hc.trans (le_max_left _ _))
  · have H : P {w | X w ≤ -s} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [nonneg] with w hw
      exact not_le.mpr (show -s < X w by linarith)
    simp only [Measure.real,H,ENNReal.toReal_zero]
    positivity

end Tail
end KiwiLean.S0003
