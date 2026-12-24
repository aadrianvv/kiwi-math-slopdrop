import KiwiLean.P4b.TailRemainder
import KiwiLean.P4b.Midpoint

/-! Uniform exponential tails for the covariance and both derivatives. -/
namespace KiwiLean.P4b
open Real Set Filter
open scoped Topology
noncomputable section

def speed (h t : ℝ) := K h t - (1+h)*R h t

variable {h t m : ℝ}

theorem R_estimate (hh : 0 < h) (hh' : h < 1) (hm : m ≤ h) (hm' : m ≤ 1-h)
    (ht : 0 < t) :
    mode (-h) t / 2 ≤ R h t ∧ R h t ≤ 10*mode (-m) t := by
  have he := (tail_terms (p := 2+2*h) (by linarith) (by linarith) ht hm').1
  have hv := (mode_pos (-h) t).le
  rw [R_tail hh]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [he.1, mode_bound ht.le (show h ≤ 1+h by linarith)]
  rw [div_le_iff₀ (by positivity)]
  have ha := mul_le_mul (show 2+2*h ≤ 4 by linarith) (mode_bound ht.le hm) hv (by norm_num)
  linarith only [he.2, ha, mode_pos (-(1+h)) t, mul_pos hh (mode_pos (-m) t)]

theorem K_estimate (hh : 0 < h) (hh' : h < 1) (hm : m ≤ h) (hm' : m ≤ 1-h)
    (ht : 0 < t) :
    K h t ∈ Icc 0 (17*mode (-m) t) := by
  have he := (tail_terms (p := 1+2*h) (by linarith) (by linarith) ht hm').1
  have hc : coeff h ≤ 1 := by unfold coeff; rw [div_le_iff₀ (by positivity)]; linarith
  rw [show K h t = coeff h * (mode (-h) t + tailTerm h (1+2*h) t) by
    unfold K tailTerm tailPower; ring]
  exact ⟨mul_nonneg (by unfold coeff; positivity) (add_nonneg (mode_pos _ _).le he.1),
    (mul_le_mul hc (add_le_add (mode_bound ht.le hm) he.2)
      (add_nonneg (mode_pos _ _).le he.1) zero_le_one).trans_eq (by ring)⟩

theorem speed_bound (hh : 0 < h) (hh' : h < 1) (hm : m ≤ h) (hm' : m ≤ 1-h)
    (ht : 0 < t) : |speed h t| ≤ 20*mode (-m) t := by
  obtain ⟨h₁,h₂⟩ := K_estimate hh hh' hm hm' ht
  obtain ⟨h₃,h₄⟩ := R_estimate hh hh' hm hm' ht
  have hv : 0 ≤ R h t := le_trans (half_pos (mode_pos _ _)).le h₃
  have ha := mul_le_mul (show 1+h ≤ 2 by linarith) h₄ hv (by norm_num)
  have he := mul_nonneg (show 0 ≤ 1+h by positivity) hv
  unfold speed
  rw [abs_le]
  constructor <;> linarith [mode_pos (-m) t]

set_option maxHeartbeats 600000 in
theorem variation_identity (hh : 0 < h) (ht : 0 < t) :
    (2+4*h)*variation h t + 4*R h t = 2*mode (-h) t -
      (2+2*h)*t*mode (-h) t + t*mode (-(1+h)) t +
      t*tailTerm h (2+2*h) t + 2*tailVariation h (2+2*h) t := by
  have hi := hasDerivAt_id' h
  have hx := ((hi.const_mul 2).const_add 2)
  have h₀ := (hi.neg.mul_const t).exp
  have h₁ := (((hi.const_add 1).neg).mul_const t).exp
  have he := ((hi.const_add 1).mul_const t).exp
  have hn := sub_pos.mpr (mode_lt_one ht)
  have hr := ((hx.const_rpow hn).sub_const 1).add (hx.mul_const (mode (-1) t))
  have hl := (((hi.const_mul 4).const_add 2).mul (hurst_deriv hh ht.le))
  have hright := (((hx.mul h₀).sub h₁).add (he.mul hr))
  have heq : (fun z ↦ (2+4*z)*R z t) =ᶠ[𝓝 h]
      (fun z ↦ (2+2*z)*mode (-z) t - mode (-(1+z)) t + tailTerm z (2+2*z) t) := by
    filter_upwards [lt_mem_nhds hh] with z hz
    rw [R_tail hz, mul_div_cancel₀ _ (by positivity)]
  have hnew := hl.unique (hright.congr_of_eventuallyEq heq)
  unfold tailTerm tailVariation tailPower tailLog mode
  simp only [Pi.add_apply, Pi.neg_apply, mode] at hnew
  linarith only [hnew]

#print axioms R_estimate
#print axioms speed_bound
#print axioms variation_identity
end
end KiwiLean.P4b
