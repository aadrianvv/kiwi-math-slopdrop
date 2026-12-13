module

public import KiwiLean.P6a.ScalarBasic

/-! The secant estimate for the parametrized entropy curve. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Set Real

variable {k t u b : ℝ} {h : ℝ → ℝ}

/-- The logarithm lies below its tangent at y. -/
private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at h'
  linarith only [h']

/-- Shannon entropy dominates the negative logarithm of the collision
probability. Apply the logarithm tangent inequality to the two masses. -/
lemma log_lower (hk : 0 < k) (ht : 0 ≤ t) : -log (X k t) ≤ H k t := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [X_zero, H_zero, one_div, log_inv, neg_neg]
  have hx : 0 < X k t := by unfold X; positivity
  have hs : 0 < k + t := by positivity
  have hp := mul_pos hs hx
  have h₁ := tangent zero_lt_one hp
  have h₂ := tangent ht hp
  rw [log_one, log_mul hs.ne' hx.ne'] at h₁
  rw [log_mul hs.ne' hx.ne'] at h₂
  have he : (k+t) * ((k+t) * X k t) = k+t^2 := by
    unfold X
    field_simp
  have hu := add_le_add (mul_le_mul_of_nonneg_left h₁ hk.le)
    (mul_le_mul_of_nonneg_left h₂ ht.le)
  unfold H
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hs]
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hu, he]

lemma Profile.log_lower (p : Profile h) (hb : b ∈ Ioc (0 : ℝ) 1) : -log b ≤ h b := by
  obtain ⟨k, hk, hx⟩ := branch hb
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨t, ht, rfl⟩ := param hk' hx
  rw [p k hk t ht]
  exact Scalar.log_lower hk' ht.1

/-- The entropy difference is bounded by a linear term and a quadratic
remainder. Both estimates come from the same logarithm tangent inequality. -/
private lemma quadratic (hk : 0 < k) (ht : 0 < t) (hu : 0 ≤ u) :
    H k t - H k u ≤ k*(t-u)*(-log t)/((k+t)*(k+u)) + k*(t-u)^2/(t*(k+u)^2) := by
  have ha : 0 < k+t := by positivity
  have hb : 0 < k+u := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (tangent ha hb) (mul_pos hk ht).le
  have h₂ : u * (t*(k+u)*(log u + log (k+t) - (log t + log (k+u)))) ≤
      u * (u*(k+t) - t*(k+u)) := by
    rcases eq_or_lt_of_le hu with rfl | hu
    · simp
    rw [← log_mul hu.ne' ha.ne', ← log_mul ht.ne' hb.ne']
    exact mul_le_mul_of_nonneg_left (tangent (mul_pos hu ha) (mul_pos ht hb)) hu.le
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha.le]

/-- The secant estimate within one branch. The quadratic remainder can
be absorbed using 1-t ≤ -log t and t-u ≤ t(1-u). -/
private lemma local_slope (hk : 0 < k) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : 0 ≤ u)
    (hut : u < t) :
    (1-t)*(H k t - H k u) < (k+t)*(X k u - X k t)*(-log t) := by
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2.le
  have htu := sub_pos.mpr hut
  have hl : 1-t < -log t := by linarith only [log_lt_sub_one_of_pos ht0 ht.2.ne]
  have hw : t-u ≤ t*(1-u) := by linarith only [mul_nonneg hu ht1]
  have hr : (1-t)*(k*(t-u)^2/(t*(k+u)^2)) < k*(t-u)*(1-u)*(-log t)/(k+u)^2 := by
    have h := (mul_lt_mul_of_pos_right hl htu).trans_le
      (mul_le_mul_of_nonneg_left hw (ht1.trans hl.le))
    field_simp
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left (quadratic hk ht0 hu) ht1).trans_lt ?_
  rw [mul_add]
  refine (add_lt_add_right hr _).trans_eq ?_
  unfold X
  field_simp
  ring

/-- The slope estimate (3), multiplied by 1-t to avoid division. -/
lemma Profile.slope_lt (p : Profile h) {n : ℕ} (hn : 1 ≤ n) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioc (0 : ℝ) 1) (hxb : X n t < b) :
    (1-t)*(H n t - h b) < (n+t)*(b-X n t)*(-log t) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases le_or_gt b (1/(n:ℝ)) with h | hg
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨u, hu, rfl⟩ := param hn' ⟨(X_mem hn' ht').1.trans hxb.le, h⟩
    have hut : u < t := lt_of_not_ge (fun hl => hxb.not_ge ((X_anti hn').antitoneOn ht' hu hl))
    rw [p n hn u hu]
    exact local_slope hn' ht hu.1 hut
  have h₀ := local_slope hn' ht le_rfl ht.1
  rw [X_zero, H_zero] at h₀
  have hlog := log_le_sub_one_of_pos (mul_pos hn' hb.1)
  rw [log_mul hn'.ne' hb.1.ne'] at hlog
  have h₁ : log n - h b ≤ (n : ℝ) * (b-1/n) := by
    rw [mul_sub, mul_one_div_cancel hn'.ne']
    linarith only [p.log_lower hb, hlog]
  have h₂ : (n : ℝ) * (1-t) ≤ (n+t) * (-log t) := by
    have hlog' : 1-t ≤ -log t := by linarith only [log_le_sub_one_of_pos ht.1]
    exact mul_le_mul (le_add_of_nonneg_right ht.1.le) hlog' (sub_nonneg.mpr ht.2.le)
      (add_pos hn' ht.1).le
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2.le),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hg.le)]

lemma Profile.slope (p : Profile h) {n : ℕ} (hn : 1 ≤ n) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioc (0 : ℝ) 1) (hxb : X n t ≤ b) :
    (1-t)*(H n t - h b) ≤ (n+t)*(b-X n t)*(-log t) := by
  rcases hxb.eq_or_lt with rfl | hl
  · rw [p n hn t ⟨ht.1.le, ht.2.le⟩, sub_self, sub_self, mul_zero, mul_zero, zero_mul]
  exact (p.slope_lt hn ht hb hl).le

end KiwiLean.P6a.Scalar
