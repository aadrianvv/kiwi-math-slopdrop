import KiwiLean.R406.Radial

/-! Growth on the negative axis and a linear rescaling estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

def level (f : ℂ → ℂ) (r : ℝ) := log ‖f (-(r:ℂ)) / f (-1)‖

namespace Radial
variable {f : ℂ → ℂ} (R : Radial f)
include R

lemma level_big : Tendsto (level f) atTop atTop := by
  obtain ⟨E,ep,P⟩ := R.prod
  apply tendsto_log_atTop.comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (1+b*E 0))] with r hr
  have rp := (le_max_left _ _).trans hr
  have rb := (le_max_right _ _).trans hr
  apply ge_of_tendsto (P (-(r:ℂ))).norm
  filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with s hs
  have e (i : ℕ) :
      ‖1 - (-(r:ℂ)+1)/(E i:ℂ)‖ = (E i - 1 + r) / E i := by
    rw [factor (zero_lt_one.trans_le (ep i)),sub_neg_eq_add,←Complex.ofReal_add,
      Complex.norm_real,norm_eq_abs,abs_of_nonneg (by linarith [ep i] : 0 ≤ E i - 1 + r)]
  simp only [e]
  have first : b ≤ (E 0 - 1 + r) / E 0 := by
    rw [le_div_iff₀ (zero_lt_one.trans_le (ep 0))]
    linarith [ep 0]
  have ne (i : ℕ) : 1 ≤ (E i - 1 + r) / E i := by
    rw [le_div_iff₀ (zero_lt_one.trans_le (ep i))];linarith
  calc b
    _ ≤ ∏ i ∈ ({0}:Finset ℕ), (E i-1+r)/E i := by simpa using first
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ hs
      (fun i _ => zero_le_one.trans (ne i)) (fun i _ _ => ne i)

lemma level_eq {r : ℝ} (rp : 0 < r) :
    level f r = log ‖f (-(r:ℂ))‖ - log ‖f (-1)‖ := by
  rw [level,norm_div,log_div (norm_ne_zero_iff.mpr (R.negative rp))
    (norm_ne_zero_iff.mpr R.base)]

lemma level_cont : ContinuousOn (level f) (Ioi 0) :=
  ((((R.entire.continuous.comp Complex.continuous_ofReal.neg).div_const _).norm).continuousOn).log
    (fun _ hr => norm_ne_zero_iff.mpr (div_ne_zero (R.negative hr) R.base))

lemma level_bound {r : ℝ} (rp : 2 ≤ r) (lp : 0 ≤ level f r)
    {z : ℂ} (nz : f (-(r:ℂ)*z) ≠ 0) :
    log ‖f (-(r:ℂ)*z) / f (-1)‖ ≤ (2*‖z‖+1) * level f r := by
  let n := ⌊2*‖z‖⌋₊+1
  have B : 2*‖z‖ ≤ n := by
    unfold n
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have D : (n:ℝ) ≤ 2*‖z‖+1 := by
    unfold n
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have N : ‖-(r:ℂ)*z‖ ≤ n*(r-1) := by
    rw [norm_mul,norm_neg,Complex.norm_real,norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ r)]
    nlinarith [norm_nonneg z]
  have L := log_le_log (norm_pos_iff.mpr (div_ne_zero nz R.base)) (R.radial_power rp N)
  rw [log_pow] at L
  exact L.trans (mul_le_mul_of_nonneg_right D lp)

lemma level_projection {x : ℝ} (xp : 0 < cos x) :
    ∀ᶠ r in atTop, level f r ≤
      (2*(cos x)⁻¹ + 1) * log ‖f (ray x r) / f (-1)‖ := by
  have T : Tendsto (fun r : ℝ => r*cos x) atTop atTop := tendsto_id.atTop_mul_const xp
  filter_upwards [T.eventually (eventually_ge_atTop 2),
    T.eventually (R.level_big.eventually (eventually_ge_atTop 0)),eventually_gt_atTop 0]
    with r rp lp hr
  have e : -((r*cos x:ℝ):ℂ) * (↑((cos x)⁻¹):ℂ) = -(r:ℂ) := by
    rw [neg_mul,←Complex.ofReal_mul,mul_inv_cancel_right₀ xp.ne']
  have L := R.level_bound (z := (↑((cos x)⁻¹):ℂ)) rp lp (by rw [e];exact R.negative hr)
  rw [e,Complex.norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr xp)] at L
  apply L.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have I : 0 < r*cos x := by positivity
  apply log_le_log (norm_pos_iff.mpr (div_ne_zero (R.negative I) R.base))
  rw [norm_div,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply R.compare
  · rw [ray,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,rot,Complex.exp_re]
    simp only [Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,
      exp_zero,one_mul,Complex.neg_re,le_refl]
  · rw [norm_neg,Complex.norm_real,norm_eq_abs,abs_of_pos I,norm_ray hr.le]
    exact mul_le_of_le_one_right hr.le (cos_le_one _)

end Radial
end Scaling
end KiwiLean.R406
