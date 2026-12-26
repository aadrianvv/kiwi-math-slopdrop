import KiwiLean.R406.FactorReplace

/-! An explicit maximum bound for an entire quotient on the quarter disk. The divisor may vanish on the boundary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Disk

theorem lower {k : ℂ → ℂ} {R M : ℝ} (dk : Differentiable ℂ k) (rp : 0 < R)
    (ne : ∀ z ∈ ball (0:ℂ) (R/2), k z ≠ 0) (mp : 0 < M)
    (lo : Real.exp (-M) ≤ ‖k 0‖) (hi : ∀ z, ‖z‖ = R → ‖k z‖ ≤ Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ R/4) : Real.exp (-(5*M)) ≤ ‖k z‖ := by
  obtain ⟨L,h0,dL,e⟩ := disk_log (half_pos rp) dk.differentiableOn ne
  have up : MapsTo L (ball (0:ℂ) (R/2)) {w : ℂ | w.re ≤ 2*M} := by
    intro w hw
    have b := upper dk rp hi ((mem_ball_zero_iff.mp hw).trans (by linarith))
    rw [e w hw, norm_mul, norm_exp] at b
    have a := (mul_le_mul_of_nonneg_right lo (Real.exp_pos (L w).re).le).trans b
    rw [←Real.exp_add,Real.exp_le_exp] at a
    change (L w).re ≤ 2*M
    linarith
  have p : z ∈ ball (0:ℂ) (R/2) := mem_ball_zero_iff.mpr (by linarith)
  have bd := borelCaratheodory_zero (by positivity) dL up (half_pos rp) p h0
  have b : ‖L z‖ ≤ 4*M := bd.trans ((div_le_iff₀ (by linarith : 0 < R/2 - ‖z‖)).mpr
    (by nlinarith))
  rw [e z p,norm_mul,norm_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (Real.exp_pos _).le)
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith [neg_le_abs (L z).re,Complex.abs_re_le_norm (L z)]

theorem quotient {f g : ℂ → ℂ} {R M : ℝ} (df : Differentiable ℂ f)
    (dg : Differentiable ℂ g) (rp : 0 < R) (mp : 0 < M) (lo : Real.exp (-M) ≤ ‖g 0‖)
    (bg : ∀ z, ‖z‖ = R → ‖g z‖ ≤ Real.exp M)
    (bf : ∀ z, ‖z‖ = R → ‖f z * g z‖ ≤ Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ R/4) : ‖f z‖ ≤ Real.exp (6*M) := by
  obtain ⟨k,dk,le,eq,ne⟩ := replace dg rp ((Real.exp_pos _).trans_le lo) bg
  have b := lower dk rp ne mp (lo.trans le) (fun w hw => (eq w hw).trans_le (bg w hw)) hz
  have h := upper (M := Real.exp M) (df.mul dk) rp (by
    intro w hw
    simpa only [Pi.mul_apply,norm_mul,eq w hw] using bf w hw)
    (show ‖z‖ < R by linarith)
  rw [Pi.mul_apply,norm_mul] at h
  have a := (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans h
  rw [←le_div_iff₀ (Real.exp_pos _),←Real.exp_sub] at a
  rwa [show M - -(5*M) = 6*M by ring] at a

end Disk
end KiwiLean.R406
