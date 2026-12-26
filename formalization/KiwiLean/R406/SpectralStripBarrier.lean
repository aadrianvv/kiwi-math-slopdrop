import KiwiLean.R406.SpectralStrip

/-! The barrier has exponential slope strictly larger than one, with
strictly positive real part even on the closed strip. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace SpectralData

def wall (z : ℂ) := Complex.exp (↑(9/8:ℝ)*z)

lemma wall_pos : 0 < cos (9/8*α) := by
  apply cos_pos_of_mem_Ioo
  unfold α
  constructor <;> linarith [pi_pos]

lemma wall_low (z : ℂ) (hz : z ∈ strip α) :
    cos (9/8*α) * exp (z.re/8) * exp z.re ≤ (wall z).re := by
  have K : |9/8*z.im| ≤ 9/8*α := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 9/8)]
    exact mul_le_mul_of_nonneg_left (show |z.im| < α from hz).le (by norm_num)
  have L := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [α_lt,pi_pos]) K
  rw [cos_abs] at L
  rw [mul_assoc,←exp_add,show z.re/8+z.re=9/8*z.re by ring,wall,Complex.exp_re,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_comm (cos _)]
  exact mul_le_mul_of_nonneg_left L (exp_pos _).le

lemma wall_re (z : ℂ) (hz : z ∈ strip α) : 0 < (wall z).re :=
  (mul_pos (mul_pos wall_pos (exp_pos _)) (exp_pos _)).trans_le (wall_low z hz)

lemma wall_bounded {J : ℂ → ℂ} {A K ε : ℝ} (ap : 0 < A) (kp : 0 < K) (ep : 0 < ε)
    (h : ∀ z ∈ strip α, (J z).re ≤ A * exp z.re) :
    Bornology.IsBounded {z ∈ strip α | K < (J z - ↑ε * wall z).re} := by
  let c := cos (9/8*α)
  have cp : 0 < c := wall_pos
  let L := log (K/A)
  let R := 8*log (A/(ε*c))
  refine isBounded_iff_forall_norm_le.mpr ⟨|L|+|R|+α,?_⟩
  rintro z ⟨hz,t⟩
  rw [Complex.sub_re,Complex.re_ofReal_mul] at t
  have lo : L < z.re := by
    apply (log_lt_iff_lt_exp (div_pos kp ap)).mpr
    rw [div_lt_iff₀ ap,mul_comm]
    linarith [h z hz,mul_pos ep (wall_re z hz)]
  have up : z.re < R := by
    have B : ε*c*exp (z.re/8) < A := by
      apply (mul_lt_mul_iff_left₀ (exp_pos z.re)).mp
      have W := mul_le_mul_of_nonneg_left (wall_low z hz) ep.le
      unfold c
      linarith [h z hz]
    have T : z.re/8 < log (A/(ε*c)) := by
      rw [lt_log_iff_exp_lt (by positivity),lt_div_iff₀ (by positivity),mul_comm]
      exact B
    unfold R
    linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply add_le_add _ (show |z.im| < α from hz).le
  exact abs_le.mpr ⟨by linarith [neg_le_abs L,abs_nonneg R],
    by linarith [le_abs_self R,abs_nonneg L]⟩

end SpectralData
end KiwiLean.R406
