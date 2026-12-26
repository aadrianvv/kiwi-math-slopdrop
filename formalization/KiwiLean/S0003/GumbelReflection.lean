import KiwiLean.S0003.GumbelLaw
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Reflection identity for the Gumbel moment generating function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Gumbel
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma transform {s : ℝ} (hs : s < 1) : mgf value law s = Gamma (1-s) := by
  rw [mgf, expectation, Real.Gamma_eq_integral (sub_pos.mpr hs)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change exp (-t) * exp (s * -log t) = exp (-t) * t ^ (1 - s - 1)
  rw [Real.rpow_def_of_pos ht]
  ring_nf

lemma around : 0 ∈ interior (integrableExpSet value law) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with s h
  change Integrable (fun w => exp (s * value w)) law
  by_contra hn
  have H := transform (show s < 1 from h)
  rw [mgf, integral_undef hn] at H
  exact (Real.Gamma_pos_of_pos (sub_pos.mpr h)).ne H

lemma reflect : (fun s => sin (π*s)) * ((fun s => mgf value law (-s)) * mgf value law)
    =ᶠ[𝓝 (0:ℝ)] (fun s => π*s) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with s h
  by_cases z : s = 0
  · simp [z]
  have lo : -1 < s := h.1
  have up : s < 1 := h.2
  simp only [Pi.mul_apply, transform (show -s < 1 by linarith), transform up, sub_neg_eq_add,
    add_comm 1 s]
  have E : Gamma (s + 1) * Gamma (1 - s) = s * (π / sin (π*s)) := by
    rw [Gamma_add_one z,mul_assoc,Gamma_mul_Gamma_one_sub]
  have nz : sin (π*s) ≠ 0 := by
    intro hn
    rw [hn, div_zero, mul_zero] at E
    exact (mul_pos (Gamma_pos_of_pos (by linarith : 0 < s+1))
      (Gamma_pos_of_pos (by linarith : 0 < 1-s))).ne' E
  rw [E]
  field_simp

#print axioms reflect
end KiwiLean.S0003.Gumbel
