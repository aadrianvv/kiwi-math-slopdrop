import KiwiLean.R199.CrossingSetup

/-!
# Averaging from the origin to twice the Hall scale

Two estimates are combined here. A fixed separation suffices when
tau ≥ 3/10; otherwise we retain the quadratic and small-prime savings.
-/

namespace KiwiLean.R199.Crossing

open Real Finset MeasureTheory Mertens
noncomputable section

private theorem ref_zero {y t : ℝ} (hy : 1 < y) (hi : t ≤ 2*a) :
    I₂ (ref y) (scale y t) = 0 := by
  have above (p : ℕ) (hp : p ∈ ref y) : scale y a < p := (mem_primes.mp hp).2.1
  unfold I₂
  rw [sum_eq_zero, mul_zero]
  intro p hp
  have empty : initial (ref y) (scale y t/p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨mem,le⟩ := mem_filter.mp hq
    have pp := (scale_pos _ _).trans (above p hp)
    have qp := (scale_pos _ _).trans (above q mem)
    have gt := mul_lt_mul (above q mem) (above p hp).le (scale_pos _ _) qp.le
    rw [← scale_add] at gt
    exact gt.not_ge (((le_div_iff₀ pp).mp le).trans (scale_inc hy (by linarith)))
  simp [empty,mass]

namespace Sample

variable {h : Sign} {y e : ℝ}

theorem tau_cap (s : Sample h y e) : tau (marks h y) y ≤ 2 :=
  (tau_le _ _).trans (by linarith [s.size,s.es])

private theorem short_triangle (s : Sample h y e) {z w : ℝ} (zp : 0 ≤ z)
    (wp : 0 < w) (up : ∀ t : ℝ, 1 ≤ t → t ≤ 2*a →
      h.avg (scale y t) ≤ z+(9/5-w)*(t-1)+3*e) :
    (∫ t in 1..2*a, mag h y t) ≤ J (2*a) + z^2/(2*w)+3*e := by
  have int := mag_int s.hy h zero_le_one (zero_lt_one.trans one_two_a).le
  have le := one_two_a.le
  have cap := (two_a_b.trans b_two).le
  have bound (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 2*a) :
      mag h y t ≤ 2*log t + max 0 (z-w*(t-1)) + 3*e := by
    apply abs_le.mpr
    constructor
    · linarith [(s.range t lo (hi.trans cap)).1,s.ep,le_max_left (0:ℝ) (z-w*(t-1))]
    · linarith [up t lo hi,log_short lo hi,le_max_right (0:ℝ) (z-w*(t-1))]
  have est := triangle_area zero_lt_one le zp wp int bound
  rw [J_one] at est
  linarith [mul_le_mul_of_nonneg_right cap s.ep.le]

private theorem raw_average (s : Sample h y e) :
    let q := tau (marks h y) y
    (∫ t in 1..2*a, mag h y t) ≤ J (2*a) + (crest q)^2/(2*(9/5)) + 3*e := by
  let q := tau (marks h y) y
  have qn : 0 ≤ q := tau_nonneg _ _
  apply s.short_triangle (crest_pos qn s.tau_cap) (by norm_num : (0:ℝ) < 9/5)
  intro t lo hi
  have range := (s.range t lo (hi.trans (two_a_b.trans b_two).le)).2.2
  have bound := I₂_max (marks_sub h y) (scale y t)
  rw [ref_zero s.hy hi] at bound
  unfold crest
  linarith only [range,bound,mul_le_mul_of_nonneg_left s.size qn,
    mul_le_mul_of_nonneg_right s.tau_cap s.ep.le]

private theorem sharp_average (s : Sample h y e) (qu : tau (marks h y) y ≤ 2/5) :
    let q := tau (marks h y) y
    let l := lam (marks h y) y
    (∫ t in 1..2*a, mag h y t) ≤ J (2*a) + q^2/10 + l/30 + 3*e := by
  have ln := lam_nonneg (marks h y) y
  have lq := lam_le s.hy (marks h y)
  have one : tau (marks h y) y ≤ 1 := by linarith
  have up (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 2*a) :
      h.avg (scale y t) ≤ front (tau (marks h y) y) (lam (marks h y) y) +
        (9/5-slope (tau (marks h y) y) (lam (marks h y) y))*(t-1)+3*e := by
    have range := (s.range t lo (hi.trans (two_a_b.trans b_two).le)).2.2
    have upper := short_pairs s.hy lo hi (marks_sub h y) s.size s.small one
    unfold slope
    linarith
  have est := s.short_triangle (front_pos ln one) (slope_pos ln qu) up
  dsimp only
  linarith only [est,short_loss ln lq qu]

private theorem add_short (s : Sample h y e) :
    (∫ t in 0..1, mag h y t) + (∫ t in 1..2*a, mag h y t) = ∫ t in 0..2*a, mag h y t :=
  intervalIntegral.integral_add_adjacent_intervals (mag_int s.hy h le_rfl zero_le_one)
    (mag_int s.hy h zero_le_one (zero_lt_one.trans one_two_a).le)

theorem early_fine (s : Sample h y e) (qu : tau (marks h y) y ≤ 3/10) :
    let q := tau (marks h y) y
    let l := lam (marks h y) y
    (∫ t in 0..2*a, mag h y t) ≤
      2*(1-a) + J (2*a) - (a/2-1/10)*q^2 - l/20 + 4*e := by
  have h₁ := s.pre.1 qu
  have h₂ := s.sharp_average (by linarith)
  dsimp only at h₂ ⊢
  linarith only [h₁,h₂,s.add_short]

theorem early_coarse (s : Sample h y e) (ql : 3/10 ≤ tau (marks h y) y) :
    (∫ t in 0..2*a, mag h y t) ≤ 0.769 + J (2*a) + 4*e := by
  rcases le_total (tau (marks h y) y) (2*log 2-1) with hi|lo
  · have h₁ := s.pre.2.1 hi
    have h₂ := s.sharp_average (by linarith [log_two_lt_d9])
    have sq : (3/10 : ℝ)^2 ≤ (tau (marks h y) y)^2 := by nlinarith
    dsimp only at h₂
    linarith only [h₁,h₂,s.add_short,lam_nonneg (marks h y) y,a_tight.1,
      mul_le_mul_of_nonneg_right a_lower.le (sq_nonneg (tau (marks h y) y)),sq]
  · have h₁ := s.pre.2.2 lo
    have h₂ := s.raw_average
    dsimp only at h₂
    linarith only [h₁,h₂,s.add_short,large_loss lo s.tau_cap]

end Sample

end
end KiwiLean.R199.Crossing
