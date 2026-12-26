import KiwiLean.R406.RayOrders

/-! Exponential growth comparisons along an unbounded scale. Upper bounds
also apply at zeros, without any convention for their logarithms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

variable {L : ℝ → ℝ} {f g : ℝ → ℂ} {a b : ℝ}

theorem Upper.mono (h : Upper L f a) (ab : a ≤ b) : Upper L f b :=
  fun x hx => h x (ab.trans_lt hx)

theorem Upper.congr_norm (h : Upper L f a) (e : ∀ r, ‖g r‖ = ‖f r‖) : Upper L g a := by
  intro b hb
  filter_upwards [h b hb] with r hr
  rwa [e]

theorem Lower.congr_norm (h : Lower L f a) (e : ∀ r, ‖g r‖ = ‖f r‖) : Lower L g a := by
  intro b hb
  filter_upwards [h b hb] with r hr
  rwa [e]

theorem Rates.congr_norm (h : Rates L f a) (e : ∀ r, ‖g r‖ = ‖f r‖) : Rates L g a :=
  ⟨h.up.congr_norm e,h.down.congr_norm e⟩

theorem Upper.mul (h : Upper L f a) (k : Upper L g b) :
    Upper L (fun r => f r * g r) (a+b) := by
  intro t ht
  let c := (t+a-b)/2
  filter_upwards [h c (by unfold c; linarith),k (t-c) (by unfold c; linarith)] with r hr kr
  rw [norm_mul]
  apply (mul_le_mul hr kr (norm_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add,←add_mul,add_sub_cancel]

theorem Lower.mul (h : Lower L f a) (k : Lower L g b) :
    Lower L (fun r => f r * g r) (a+b) := by
  intro t ht
  let c := (t+a-b)/2
  filter_upwards [h c (by unfold c; linarith),k (t-c) (by unfold c; linarith)] with r hr kr
  rw [norm_mul]
  have H := mul_le_mul hr kr (exp_pos _).le (norm_nonneg _)
  rwa [←exp_add,←add_mul,add_sub_cancel] at H

theorem Upper.square (h : Upper L f a) : Upper L (fun r => f r ^ 2) (2*a) := by
  simpa only [two_mul,sq] using h.mul h

theorem Lower.square (h : Lower L f a) : Lower L (fun r => f r ^ 2) (2*a) := by
  simpa only [two_mul,sq] using h.mul h

theorem Upper.of_square (h : Upper L (fun r => f r ^ 2) a) : Upper L f (a/2) := by
  intro t ht
  filter_upwards [h (2*t) (by linarith)] with r hr
  rw [norm_pow,mul_assoc,two_mul,exp_add,←sq] at hr
  exact le_of_sq_le_sq hr (exp_pos _).le

theorem Upper.cancel (h : Upper L (fun r => f r * g r) a) (k : Lower L g b) :
    Upper L f (a-b) := by
  intro t ht
  let c := (a+b+t)/2
  filter_upwards [h c (by unfold c; linarith),k (c-t) (by unfold c; linarith)] with r hr kr
  apply le_of_mul_le_mul_right _ (exp_pos ((c-t)*L r))
  rw [←exp_add,←add_mul,add_sub_cancel]
  rw [norm_mul] at hr
  exact (mul_le_mul_of_nonneg_left kr (norm_nonneg _)).trans hr

theorem Lower.cancel (h : Lower L (fun r => f r * g r) a) (k : Upper L g b) :
    Lower L f (a-b) := by
  intro t ht
  let c := (a+b+t)/2
  filter_upwards [h c (by unfold c; linarith),k (c-t) (by unfold c; linarith)] with r hr kr
  apply le_of_mul_le_mul_right _ (exp_pos ((c-t)*L r))
  rw [←exp_add,←add_mul,add_sub_cancel]
  rw [norm_mul] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left kr (norm_nonneg _))

private theorem exp_gap (big : Tendsto L atTop atTop) {c d : ℝ} (h : c < d) (cp : 0 < c) :
    ∀ᶠ r in atTop, exp (c*L r) + 1 ≤ exp (d*L r) := by
  filter_upwards [big.eventually (eventually_ge_atTop 0),
    (tendsto_exp_atTop.comp (big.const_mul_atTop (sub_pos.mpr h))).eventually
      (eventually_ge_atTop 2)] with r hr br
  have E := one_le_exp_iff.mpr (mul_nonneg cp.le hr)
  have D := mul_le_mul_of_nonneg_right
    (show 2 ≤ exp ((d-c)*L r) from br) (exp_pos (c*L r)).le
  rw [←exp_add,←add_mul,sub_add_cancel] at D
  linarith

theorem Upper.sub_one (h : Upper L f a) (big : Tendsto L atTop atTop) :
    Upper L (fun r => f r - 1) (max 0 a) := by
  intro t ht
  obtain ⟨c,hc,ct⟩ := exists_between ht
  filter_upwards [h c (max_lt_iff.mp hc).2,exp_gap big ct (max_lt_iff.mp hc).1] with r hr kr
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  exact (add_le_add_left hr _).trans kr

theorem Lower.sub_one (h : Lower L f a) (big : Tendsto L atTop atTop) (ap : 0 < a) :
    Lower L (fun r => f r - 1) a := by
  intro t ht
  obtain ⟨c,hc,ca⟩ := exists_between (max_lt ap ht)
  obtain ⟨d,hd,da⟩ := exists_between ca
  filter_upwards [h d da,exp_gap big hd (max_lt_iff.mp hc).1,
    big.eventually (eventually_ge_atTop 0)] with r hr kr lr
  have J := norm_sub_norm_le (f r) 1
  rw [norm_one] at J
  have D := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (max_lt_iff.mp hc).2.le lr)
  linarith

theorem Upper.tendsto_zero (h : Upper L f a) (big : Tendsto L atTop atTop) (an : a < 0) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨b,hb,bn⟩ := exists_between an
  exact squeeze_zero_norm' (h b hb) (tendsto_exp_atBot.comp (big.const_mul_atTop_of_neg bn))

theorem Lower.eventually_gt (h : Lower L f a) (big : Tendsto L atTop atTop) (ap : 0 < a)
    (M : ℝ) : ∀ᶠ r in atTop, M < ‖f r‖ := by
  obtain ⟨b,bp,hb⟩ := exists_between ap
  filter_upwards [h b hb,(tendsto_exp_atTop.comp (big.const_mul_atTop bp)).eventually
    (eventually_gt_atTop M)] with r hr br
  exact lt_of_lt_of_le br hr

end KiwiLean.R406
