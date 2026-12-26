import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A common integrable bound after taking any positive absolute power. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

namespace Tail

def cap (K : ℝ) (t : ℝ) := min 1 (K * t ^ (-2:ℝ))

lemma cap_int {K : ℝ} (hk : 0 ≤ K) : IntegrableOn (cap K) (Ioi 0) := by
  have m : Measurable (cap K) := by unfold cap; fun_prop
  have h (t : ℝ) (p : 0 < t) : ‖cap K t‖ = cap K t := by
    apply Real.norm_of_nonneg
    unfold cap
    positivity
  have a : IntegrableOn (cap K) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1:ℝ)) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)).mono'
      m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [h t ht.1]
    exact min_le_left _ _
  have b : IntegrableOn (cap K) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)).const_mul K).mono' m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [h t (zero_lt_one.trans ht)]
    exact min_le_right _ _
  apply (a.union b).mono_set
  intro t ht
  rcases le_or_gt t 1 with q | q
  · exact Or.inl ⟨ht,q⟩
  · exact Or.inr q

lemma power_envelope {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, ∀ q : ℝ, q ≤ 1 →
      q ≤ C * exp (-(b * t ^ p⁻¹)) + C * (t ^ p⁻¹) ^ (-(p*2)) → q ≤ cap K t := by
  obtain ⟨T,ht⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (inv_pos.mpr hp)).eventually
      ((isLittleO_rpow_exp_pos_mul_atTop (p*2) hb).def zero_lt_one))
  refine ⟨max (T^2) (2*|C|),le_max_of_le_left (sq_nonneg _),?_⟩
  intro t tp q hq h
  refine le_min hq ?_
  rw [Real.rpow_neg tp.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_or_gt T t with e|e
  · have u := ht t e
    have eq : (t ^ p⁻¹) ^ (p*2) = t^2 := by
      rw [← Real.rpow_mul tp.le, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, Real.rpow_two]
    simp only [eq, one_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (exp_pos _).le] at u
    rw [exp_neg, Real.rpow_neg (by positivity), eq] at h
    have le : C * (exp (b * t ^ p⁻¹))⁻¹ ≤ |C| * (t^2)⁻¹ :=
      mul_le_mul (le_abs_self C) (by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) u) (by positivity) (abs_nonneg _)
    have le' := mul_le_mul_of_nonneg_right (le_abs_self C) (show 0 ≤ (t^2)⁻¹ by positivity)
    apply le_max_of_le_right
    rw [← le_div_iff₀ (by positivity), div_eq_mul_inv]
    linarith
  · apply le_max_of_le_left
    exact (mul_le_of_le_one_left (sq_nonneg t) hq).trans (by nlinarith)

end Tail
end KiwiLean.S0003
