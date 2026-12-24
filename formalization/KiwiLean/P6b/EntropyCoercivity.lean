import Mathlib

/-! P6b §4: elementary entropy-gap coercivity, without a Taylor
remainder. The derivative of 2L·x log x - x² is decreasing on [L,∞).
The collision constraint absorbs the resulting quadratic terms. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

private theorem log_scaled_le {L x y : ℝ} (hL : 0 < L) (hx : L ≤ x) (hxy : x ≤ y) :
    L * (Real.log y - Real.log x) ≤ y - x := by
  have hx' := hL.trans_le hx
  have hy' := hx'.trans_le hxy
  have hl := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne'] at hl
  have h : Real.log y - Real.log x ≤ (y-x)/x := by
    rw [sub_div,div_self hx'.ne']
    exact hl
  have hh := mul_le_mul_of_nonneg_left h hL.le
  refine hh.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hx',mul_comm L]
  exact mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hxy)

/-- Uniform quadratic majorant for the entropy summand on [L,∞). -/
theorem xlog_tangent_upper {L x y : ℝ} (hL : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    x*Real.log x ≤ y*Real.log y + (Real.log y+1)*(x-y) + (x-y)^2/(2*L) := by
  let f (z : ℝ) := 2*L*(z*Real.log z)-z^2
  let d (z : ℝ) := 2*L*(Real.log z+1)-2*z
  have hder (z : ℝ) (hz : L ≤ z) : HasDerivAt f (d z) z := by
    have hz' := hL.trans_le hz
    have hid : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
    have hm : HasDerivAt (fun w : ℝ ↦ w*Real.log w) (Real.log z+1) z := by
      refine (hid.mul (Real.hasDerivAt_log hz'.ne')).congr_deriv ?_
      simp [hz'.ne']
    refine ((hm.const_mul (2*L)).sub (hid.pow 2)).congr_deriv ?_
    simp [d]
  have hdec {r s : ℝ} (hr : L ≤ r) (hrs : r ≤ s) : d s ≤ d r := by
    unfold d
    linarith only [log_scaled_le hL hr hrs]
  have hmvt {r s : ℝ} (hr : L ≤ r) (hrs : r < s) :
      ∃ z, r < z ∧ z < s ∧ f s-f r = d z*(s-r) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d hrs
      (fun z hz ↦ (hder z (hr.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hder z (hr.trans hz.1.le))
    exact ⟨z,hz.1,hz.2,((eq_div_iff (sub_ne_zero.mpr hrs.ne')).mp he).symm⟩
  have he : f x-f y ≤ d y*(x-y) := by
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · obtain ⟨z,hz,hzy,he⟩ := hmvt hx hxy
      have hh := mul_le_mul_of_nonneg_right (hdec (hx.trans hz.le) hzy.le)
        (sub_nonneg.mpr hxy.le)
      linarith only [he,hh]
    · rw [hxy]
      simp
    · obtain ⟨z,hz,_,he⟩ := hmvt hy hxy
      rw [he]
      exact mul_le_mul_of_nonneg_right (hdec hy hz.le) (sub_nonneg.mpr hxy.le)
  unfold f d at he
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [he]

/-- The finite estimate in the open branch. The label i₀ has mass b
in the reference vector; all other t labels have mass a. The
displacement u = x(i₀)-b is nonnegative, with an explicit one-sided
linear entropy cost after absorbing the quadratic errors. -/
theorem entropy_gap_linear {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i₀ : I) {t : ℕ} (ht : Fintype.card I = t+1)
    {a b L l : ℝ} (hba : b < a) (hm : (t : ℝ)*a+b = 1)
    (hs : ∑ i, x i = 1) (hc : ∑ i, x i^2 ≤ (t : ℝ)*a^2+b^2)
    (hL : 0 < L) (hLa : L ≤ a) (hLx : ∀ i, i ≠ i₀ → L ≤ x i)
    (hl : 0 < l) (hlb : l ≤ b) :
    0 ≤ x i₀-b ∧
    (x i₀-b)*(Real.log a-Real.log b-(a-b)/L-(x i₀-b)/(2*l)) ≤
      -(∑ i, x i*Real.log (x i)) + ((t : ℝ)*(a*Real.log a)+b*Real.log b) := by
  let J := (univ : Finset I).erase i₀
  let u := x i₀-b
  have hJ : J.card = t := by simp [J,card_erase_of_mem,ht]
  have hsum : ∑ i ∈ J, (x i-a) = -u := by
    rw [sum_sub_distrib,sum_const,hJ,nsmul_eq_mul]
    have h : (∑ i ∈ J, x i) + x i₀ = 1 :=
      (sum_erase_add _ _ (mem_univ i₀)).trans hs
    unfold u
    linarith only [h,hm]
  have hsq : (∑ i ∈ J, (x i-a)^2) + u^2 ≤ 2*(a-b)*u := by
    have h₁ : ∑ i ∈ J, (x i-a)^2 = ∑ i ∈ J, (x i^2 - 2*a*(x i-a) - a^2) := by
      refine sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,hsum,sum_const,hJ,nsmul_eq_mul] at h₁
    have h₂ : (∑ i ∈ J, x i^2) + x i₀^2 ≤ (t : ℝ)*a^2+b^2 :=
      (sum_erase_add _ (fun i ↦ x i^2) (mem_univ i₀)).trans_le hc
    unfold u at h₁ ⊢
    linarith only [h₁,h₂]
  have hs₀ : 0 ≤ ∑ i ∈ J, (x i-a)^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right
    ((add_nonneg hs₀ (sq_nonneg _)).trans hsq) (mul_pos (by norm_num) (sub_pos.mpr hba))
  refine ⟨hu,?_⟩
  have hmain := sum_le_sum (s := J) (fun i hi ↦
    xlog_tangent_upper hL (hLx i (mem_erase.mp hi).1) hLa)
  rw [sum_add_distrib,sum_add_distrib,sum_const,hJ,nsmul_eq_mul,← mul_sum,hsum] at hmain
  simp only [div_eq_mul_inv,← sum_mul] at hmain
  have hlarge : (∑ i ∈ J, (x i-a)^2)*(2*L)⁻¹ ≤ (a-b)/L*u := by
    have h : (∑ i ∈ J, (x i-a)^2) ≤ 2*(a-b)*u := by linarith only [hsq,sq_nonneg u]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2*L)⁻¹)).trans_eq ?_
    field_simp
  have hsmall := xlog_tangent_upper hl (hlb.trans (sub_nonneg.mp hu)) hlb
  have hlog : (∑ i ∈ J, x i*Real.log (x i)) + x i₀*Real.log (x i₀) =
      ∑ i, x i*Real.log (x i) := sum_erase_add _ _ (mem_univ i₀)
  let P := (t : ℝ)*(a*Real.log a) + (Real.log a+1)*(-u) + (a-b)/L*u
  let Q := b*Real.log b + (Real.log b+1)*u + u*(u/(2*l))
  have hbig : (∑ i ∈ J, x i*Real.log (x i)) ≤ P :=
    hmain.trans (add_le_add le_rfl hlarge)
  have hsmall' : x i₀*Real.log (x i₀) ≤ Q := by
    refine hsmall.trans_eq ?_
    unfold Q u
    ring
  have hall := add_le_add hbig hsmall'
  rw [hlog] at hall
  change u*(Real.log a-Real.log b-(a-b)/L-u/(2*l)) ≤ _
  calc
    _ = -(P+Q) + ((t : ℝ)*(a*Real.log a)+b*Real.log b) := by
      unfold P Q
      ring
    _ ≤ _ := add_le_add (neg_le_neg hall) le_rfl

#print axioms xlog_tangent_upper
#print axioms entropy_gap_linear
end
end KiwiLean.P6b
