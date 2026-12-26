import KiwiLean.S0003.HeatPotential
import KiwiLean.S0003.NewtonLimit

/-! The singular Newton kernel is a positive mixture of Gaussian
kernels. At the diagonal the corresponding power integral diverges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

lemma singular_integral (p : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ p)) = ∞ := by
  by_contra e
  refine not_integrableOn_Ioi_rpow p ((lintegral_ofReal_ne_top_iff_integrable
    (f := fun t : ℝ => t^p) (by fun_prop) ?_).mp e)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact rpow_nonneg (le_of_lt ht) p

lemma gaussian_fundamental {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal (t ^ (-(p+1))) * ENNReal.ofReal (exp (-t⁻¹*q))) =
      ENNReal.ofReal (Gamma p) * ENNReal.ofReal q ^ (-p) := by
  rcases hq.eq_or_lt with rfl|q0
  · simp only [mul_zero,exp_zero,ENNReal.ofReal_one,mul_one,ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_neg_of_pos hp),singular_integral]
    exact (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Gamma_pos_of_pos hp)).ne').symm
  have B : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] Rayleigh.gaussian p q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le
  have L := ofReal_integral_eq_lintegral_ofReal (Rayleigh.gaussian_integrable hp q0) B
  rw [Rayleigh.gaussian_integral hp q0,mul_comm,ENNReal.ofReal_mul (Gamma_pos_of_pos hp).le,
    ← ENNReal.ofReal_rpow_of_pos q0] at L
  refine Eq.trans ?_ L.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold Rayleigh.gaussian
  rw [ENNReal.ofReal_mul (rpow_nonneg (le_of_lt ht) _),
    show -t⁻¹*q = -q/t by ring]

def gaussianMix (d : ℕ) (t : ℝ) (p : Space d × Space d) :=
  ENNReal.ofReal (t ^ (-(-power d+1))) *
    ENNReal.ofReal (exp (-t⁻¹ * ‖p.1-p.2‖^2))

theorem newton_gaussian_mix (hd : 3 ≤ d) (x y : Space d) :
    (∫⁻ t in Ioi (0:ℝ), gaussianMix d t (x,y)) =
      ENNReal.ofReal (Gamma (-power d)) * weight x y := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  have H := gaussian_fundamental (show 0 < -power d by unfold power; linarith)
    (sq_nonneg ‖x-y‖)
  rw [neg_neg,ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.rpow_natCast_mul,
    show (↑(2:ℕ):ℝ)*power d = 2-d by unfold power; push_cast; ring] at H
  exact H

end Newton
end KiwiLean.S0003
