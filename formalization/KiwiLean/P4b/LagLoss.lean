import KiwiLean.P4b.UniformShapes

/-! Quantitative estimates for finite Hurst variations and time dilations. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

variable {l m h t u C a b : ℝ}

theorem lag_loss (hl : 0 < l) (hc : 0 < C) (hs : Shapes l C)
    (hh : h ∈ band l) (hm : 0 < m) (hm₁ : m ≤ h) (hm₂ : m ≤ 1-h)
    (hu : 1 ≤ u) (hu' : u ≤ 2) (ht : 0 ≤ t) :
    |R h (u*t) - R h t| ≤ 2*C*(u-1)*(1+t)*lagWeight m t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [lagWeight]
  rcases hu.eq_or_lt with rfl | hu
  · simp
  obtain ⟨r, hr, he⟩ := lag_mvt (band_pos hl hh) hu ht
  have hr' := ht.trans hr.1
  have hv := (hs h hh m hm hm₁ hm₂ r hr').2
  have hp : exp (-m*r) ≤ exp (-m*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr.1.le (neg_nonpos.mpr hm.le))
  have hs' : min r 1 * t ≤ 2*(1+t)*min (t^2) 1 := by
    rcases le_total t 1 with h₁ | h₁
    · rw [min_eq_left (show t^2 ≤ 1 by nlinarith)]
      have h₂ : r ≤ 2*t := hr.2.le.trans (mul_le_mul_of_nonneg_right hu' ht.le)
      linarith only [mul_le_mul_of_nonneg_right ((min_le_left r 1).trans h₂) ht.le,
        show 0 ≤ t^3 by positivity]
    rw [min_eq_right (show 1 ≤ t^2 by nlinarith)]
    linarith only [mul_le_mul_of_nonneg_right (min_le_right r 1) ht.le, ht]
  rw [he, abs_mul, abs_of_pos (mul_pos (sub_pos.mpr hu) ht)]
  have he' := sub_pos.mpr hu
  calc
    _ ≤ C * min r 1 * exp (-m*t) * ((u-1)*t) :=
      mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
        (by positivity)
    _ = C*(u-1)*exp (-m*t)*(min r 1*t) := by ring
    _ ≤ C*(u-1)*exp (-m*t)*(2*(1+t)*min (t^2) 1) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by unfold lagWeight; ring

theorem hurst_loss (hl : 0 < l) (hs : Shapes l C)
    (ha : a ∈ band l) (hb : b ∈ band l) (ht : 0 ≤ t) :
    |R b t - R a t| ≤ C * |b-a| * (1+t)*lagWeight l t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [lagWeight, R_zero (band_pos hl ha), R_zero (band_pos hl hb)]
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm b a]
    exact this hb ha (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨x,hx,he⟩ := hurst_mvt (band_pos hl ha) hab ht.le
  have hx' : x ∈ band l := ⟨ha.1.trans hx.1.le,hx.2.le.trans hb.2⟩
  have hh := (hs x hx' l hl hx'.1 (by linarith [hx'.2]) t ht).1
  rw [he, abs_mul]
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg (b-a))).trans_eq (by ring)

theorem weighted_absorb (hm : 0 < m) (ht : 0 ≤ t) :
    (1+t)*lagWeight m t ≤ (1+2/m)*lagWeight (m/2) t := by
  have hh := mul_le_mul_of_nonneg_left (mode_absorb hm ht)
    (show 0 ≤ min (t^2) 1 by positivity)
  unfold lagWeight
  unfold mode at hh
  linarith only [hh]

#print axioms lag_loss
#print axioms hurst_loss
end
end KiwiLean.P4b
