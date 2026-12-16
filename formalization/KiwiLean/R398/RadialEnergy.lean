import KiwiLean.R398.RadialSolution
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Maximum bound for the complex radial solution

In divergence form the weighted real energy
Re(conj(f) p f') has derivative p(|f'|² + Re(s)|f|²/3).
Its initial value is zero. Thus |f|² is nondecreasing on the
closed interval, even though the right endpoint is singular.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology ComplexConjugate
noncomputable section

def density (x : ℝ) : ℝ := Real.sin (x/2) ^ (2/3:ℝ)
def flux (s : ℂ) (x : ℝ) : ℂ := density x * first s x
def fluxRate (s : ℂ) (x : ℝ) : ℂ := (density x:ℂ) * s * value s x / 3
def energy (s : ℂ) (x : ℝ) : ℝ := (conj (value s x) * flux s x).re

theorem sine_pos {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) : 0 < Real.sin (x/2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

theorem density_pos {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) : 0 < density x :=
  Real.rpow_pos_of_pos (sine_pos h) _

theorem density_continuous : Continuous density := by
  unfold density
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))

theorem density_deriv {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt density (density x * Real.cot (x/2) / 3) x := by
  have p := sine_pos h
  have d := (((hasDerivAt_id' x).div_const 2).sin).rpow_const (p := 2/3) (Or.inl p.ne')
  apply d.congr_deriv
  rw [density,Real.rpow_sub_one p.ne',Real.cot_eq_cos_div_sin]
  ring

theorem flux_continuous (s : ℂ) : ContinuousOn (flux s) (Ico (0:ℝ) (2*π)) := by
  exact (Complex.continuous_ofReal.comp density_continuous).continuousOn.mul
    (fun _ h => (first_deriv s h).continuousAt.continuousWithinAt)

theorem fluxRate_continuous (s : ℂ) : Continuous (fluxRate s) := by
  unfold fluxRate
  exact (((Complex.continuous_ofReal.comp density_continuous).mul continuous_const).mul
    (value_continuous s)).div_const _

theorem flux_deriv (s : ℂ) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (flux s) (fluxRate s x) x := by
  apply ((density_deriv h).ofReal_comp.mul (first_deriv s (Ioo_subset_Ico_self h))).congr_deriv
  simp only [ofReal_div,ofReal_mul,ofReal_ofNat,fluxRate]
  linear_combination ((density x:ℂ)/3) * equation s h

theorem energy_deriv (s : ℂ) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (energy s) (density x * (‖first s x‖^2 + s.re * ‖value s x‖^2 / 3)) x := by
  have a := (value_deriv s (Ioo_subset_Ico_self h)).star.mul (flux_deriv s h)
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x a).congr_deriv
  change (conj (first s x) * flux s x + conj (value s x) * fluxRate s x).re = _
  unfold flux fluxRate
  rw [show conj (first s x) * ((density x:ℂ) * first s x) =
    (density x:ℂ) * (first s x * conj (first s x)) by ring,
    show conj (value s x) * ((density x:ℂ) * s * value s x / 3) =
      (density x:ℂ) * s * (value s x * conj (value s x)) / 3 by ring,
    mul_conj,mul_conj,← Complex.sq_norm,← Complex.sq_norm]
  simp [-Complex.ofReal_pow]
  ring

theorem energy_nonneg {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    0 ≤ energy s x := by
  have c : ContinuousOn (energy s) (Ico (0:ℝ) (2*π)) := by
    exact Complex.continuous_re.comp_continuousOn
      (((continuous_star.comp (value_continuous s)).continuousOn).mul (flux_continuous s))
  have mono : MonotoneOn (energy s) (Ico (0:ℝ) (2*π)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) c
    · rw [interior_Ico]
      exact fun _ hx => (energy_deriv s hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(energy_deriv s ht).deriv]
      have p := density_pos ht
      positivity
  have b := mono (left_mem_Ico.mpr (by positivity)) (Ioo_subset_Ico_self h) h.1.le
  simpa only [energy,flux,first_zero,mul_zero,zero_re] using b

theorem square_deriv (s : ℂ) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (fun t => ‖value s t‖^2) (2 * (conj (value s x) * first s x).re) x := by
  have a := value_deriv s (Ioo_subset_Ico_self h)
  have f : (fun t => ‖value s t‖^2) = fun t => (value s t * conj (value s t)).re := by
    funext t
    rw [mul_conj,ofReal_re,Complex.sq_norm]
  rw [f]
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (a.mul a.star)).congr_deriv
  change (first s x * conj (value s x) + value s x * conj (first s x)).re = _
  simp [mul_re]
  ring

theorem value_norm {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Icc (0:ℝ) (2*π)) :
    ‖value s x‖ ≤ 1 := by
  have mono : MonotoneOn (fun t => ‖value s t‖^2) (Icc (0:ℝ) (2*π)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((value_continuous s).norm.pow _).continuousOn
    · rw [interior_Icc]
      exact fun _ hx => (square_deriv s hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change 0 ≤ deriv (fun u => ‖value s u‖^2) t
      rw [(square_deriv s ht).deriv]
      have a := energy_nonneg lo ht
      rw [energy,flux,mul_left_comm,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at a
      exact mul_nonneg (by norm_num) (nonneg_of_mul_nonneg_right a (density_pos ht))
  have b := mono h (right_mem_Icc.mpr (by positivity)) h.2
  change ‖value s x‖^2 ≤ ‖value s (2*π)‖^2 at b
  rw [value_right lo,norm_one] at b
  exact le_of_sq_le_sq b zero_le_one

end
end KiwiLean.R398.Arm.Transform.Radial
