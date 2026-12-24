import KiwiLean.P4b.FBMKernel
import KiwiLean.P4b.LampertiCovariance

/-! Lamperti normalization for the integrated covariance. -/
namespace KiwiLean.P4b.FBM
open Real
noncomputable section

def weight (h s : ℝ) := √(2+2*h) * exp (-(1+h)*s)

theorem weight_pos {h : ℝ} (hh : 0 < h) (s : ℝ) : 0 < weight h s := by
  unfold weight
  positivity

set_option maxHeartbeats 800000 in
theorem scaled_kernel {h s t : ℝ} (hh : 0 < h) (hst : s ≤ t) :
    weight h s * weight h t * areaCov h (exp s) (exp t) = R h (t-s) := by
  let z := exp (-(1+h)*s) * exp (-(1+h)*t)
  have he : weight h s * weight h t = (2+2*h)*z := by
    unfold weight z
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
  have ha : z * (exp t * (exp s)^(2*h+1)) = mode (-h) (t-s) := by
    unfold mode z
    rw [← Real.exp_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hb : z * (exp s * (exp t)^(2*h+1)) = mode h (t-s) := by
    unfold mode z
    rw [← Real.exp_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hc : z * (exp s)^(2*h+2) = mode (-(1+h)) (t-s) := by
    unfold mode z
    rw [← Real.exp_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hd : z * (exp t)^(2*h+2) = mode (1+h) (t-s) := by
    unfold mode z
    rw [← Real.exp_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hf : z * (exp t-exp s)^(2*h+2) =
      mode (1+h) (t-s) * (1-mode (-1) (t-s))^(2+2*h) := by
    have hg : exp t - exp s = exp t * (1-mode (-1) (t-s)) := by
      rw [mul_one_sub,mode,← Real.exp_add,show t + -1*(t-s) = s by ring]
    have hn : mode (-1) (t-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hg,Real.mul_rpow (exp_pos _).le (sub_nonneg.mpr hn),← mul_assoc,hd,add_comm (2*h) 2]
  rw [he,mul_assoc,areaCov,← mul_div_assoc,mul_sub,mul_add,ha,hb,
    ← mul_div_assoc z,mul_sub z,mul_add z,hc,hd,hf]
  unfold R coeff
  field_simp
  ring

#print axioms scaled_kernel
end
end KiwiLean.P4b.FBM
