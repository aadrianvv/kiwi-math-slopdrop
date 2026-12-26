import KiwiLean.R406.SchottkyCentral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Above order one the limiting profile increases as it approaches the positive ray from either side. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


theorem tilt {ρ : ℝ} (lo : 1 < ρ) (hi : ρ ≤ 3/2) :
    cos (ρ*π) ≤ 0 ∧ sin (ρ*π) < 0 := by
  have a : π < ρ*π := by nlinarith [pi_pos]
  have b : ρ*π ≤ π + π/2 := by nlinarith [pi_pos]
  refine ⟨cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) b,?_⟩
  have s := sin_pos_of_pos_of_lt_pi (by linarith : 0 < ρ*π-π) (by linarith [pi_pos])
  rw [sin_sub_pi] at s
  linarith

theorem drop {ρ C : ℝ} (lo : 1 < ρ) (hi : ρ ≤ 3/2) (cp : 0 < C) (D : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧
      D*b^2 < C*exp (-ρ)*(cos (ρ*π) - cos (ρ*(π-b))) := by
  let f := fun t : ℝ => C*exp (-ρ)*(cos (ρ*π) - cos (ρ*(π-t))) - D*t^2
  have d : HasDerivAt f (C*exp (-ρ)*(-ρ*sin (ρ*π))) 0 := by
    have H := ((((hasDerivAt_id' (0:ℝ)).const_sub π).const_mul ρ).cos.const_sub
      (cos (ρ*π))).const_mul (C*exp (-ρ))
    exact (H.sub (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul D)).congr_deriv
      (by norm_num; left; ring)
  have p := mul_pos (mul_pos cp (exp_pos (-ρ))) (mul_pos_of_neg_of_neg
    (by linarith : -ρ < 0) (tilt lo hi).2)
  obtain ⟨b,hb,hp,hl⟩ := ((d.tendsto_slope_zero_right.eventually (lt_mem_nhds p)).and
    ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and ((show ∀ᶠ u : ℝ in 𝓝 0, u < 1/2 from
      gt_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < b at hp
  rw [zero_add,smul_eq_mul] at hb
  have t := pos_of_mul_pos_right hb (inv_nonneg.mpr hp.le)
  rw [show f 0 = 0 by simp [f],sub_zero] at t
  exact ⟨b,hp,hl,sub_pos.mp t⟩

end Wide
end KiwiLean.R406
