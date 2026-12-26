import Mathlib.MeasureTheory.Integral.Gamma

/-! Integrating a Gaussian heat upper bound in time. Its Green
singularity has the exact power required in dimensions above two. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

def gaussian (p b t : ℝ) := t ^ (-(p+1)) * exp (-b/t)

lemma gaussian_integral {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), gaussian p b t = b ^ (-p) * Gamma p := by
  let G := fun x : ℝ => x ^ (p-1) * exp (-b*x^(1:ℝ))
  have J : ∫ t in Ioi (0:ℝ), G t = b ^ (-p) * Gamma p := by
    simpa [G] using integral_rpow_mul_exp_neg_mul_rpow
      zero_lt_one (show -1 < p-1 by linarith) hb
  rw [← J,← integral_comp_rpow_Ioi G (show (-1:ℝ) ≠ 0 by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t tp => ?_)
  unfold gaussian G
  rw [smul_eq_mul,abs_neg,abs_one,one_mul,rpow_one,← rpow_mul (le_of_lt tp),
    ← mul_assoc,← rpow_add tp,rpow_neg_one,div_eq_mul_inv]
  congr 2
  ring

lemma gaussian_integrable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    IntegrableOn (gaussian p b) (Ioi 0) := by
  by_contra e
  have H := integral_undef e
  rw [gaussian_integral hp hb] at H
  exact (mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos hp)).ne' H

lemma gaussian_occupation {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {A : ℝ} (an : 0 ≤ A) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 2))
    (bound : ∀ t ∈ Ioc (0:ℝ) 2, f t ≤ A * gaussian p b t) :
    (∫ t in Ioc (0:ℝ) 2, f t) ≤ A * (b ^ (-p) * Gamma p) := by
  rw [← gaussian_integral hp hb,← integral_const_mul]
  have sub : Ioc (0:ℝ) 2 ⊆ Ioi 0 := fun _ h => h.1
  have B := (gaussian_integrable hp hb).const_mul A
  refine (setIntegral_mono_on hf (B.mono_measure (Measure.restrict_mono sub le_rfl)) measurableSet_Ioc bound).trans ?_
  apply setIntegral_mono_set B _ (Eventually.of_forall sub)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t tp
  exact mul_nonneg an (mul_nonneg (rpow_nonneg (le_of_lt tp) _) (exp_pos _).le)

end Rayleigh
end KiwiLean.S0003
