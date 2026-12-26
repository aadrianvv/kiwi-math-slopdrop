import KiwiLean.R406.SpectralCenter

/-! A bounded argument gives a quantitative lower bound in the strip
by a holomorphic map into a half-plane. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace SpectralData

theorem strip_lower {H : ℂ → ℂ} (d : DifferentiableOn ℂ H (strip α))
    (h : ∀ z ∈ strip α, |(H z).im| ≤ 4*π/5) :
    ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, 0≤x → c ≤ exp (2*x)*exp (H (x+↑(π/5)*Complex.I)).re := by
  let F (z : ℂ) := -Complex.exp (↑(-5/8:ℝ)*H z)
  have D : DifferentiableOn ℂ F (strip α) := (d.const_mul _).cexp.neg
  have K (z) (hz : z ∈ strip α) : (F z).re ≤ 1 := by
    obtain ⟨p,q⟩ := abs_le.mp (h z hz)
    have C := cos_nonneg_of_mem_Icc (show (-5/8:ℝ)*(H z).im ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith,by linarith⟩)
    unfold F
    rw [Complex.neg_re,Complex.exp_re,Complex.im_ofReal_mul]
    exact (neg_nonpos.mpr (mul_nonneg (exp_pos _).le C)).trans zero_le_one
  let M := 5+3*‖F 0‖
  have mp : 0 < M := by unfold M;positivity
  refine ⟨exp (-(8/5)*log M),exp_pos _,fun x hx => ?_⟩
  have B := strip_tilt D K x hx
  change ‖-Complex.exp (↑(-5/8:ℝ)*H _)‖ ≤ M*exp (5/4*x) at B
  rw [norm_neg,Complex.norm_exp,Complex.re_ofReal_mul,←exp_log mp,←exp_add,exp_le_exp] at B
  rw [←exp_add,exp_le_exp]
  linarith

#print axioms strip_lower
end SpectralData
end KiwiLean.R406
