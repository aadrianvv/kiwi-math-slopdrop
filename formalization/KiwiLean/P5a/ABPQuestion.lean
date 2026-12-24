module

public import KiwiLean.P5a.SimpleSharp

/-! # Angel–Balka–Peres Question 5.1

The upper exponent is uniform over all centered walks with finite
positive variance. No smaller exponent works even for fair steps.
The endpoint constant one at exponent 3/2 is not claimed. -/

@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory Real Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {a : ℝ}

private theorem separate_scales {a b : ℝ} (hab : a < b) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * (√n * (log n)^a) < √n * (log n)^b := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp ht
  filter_upwards [ht.eventually_gt_atTop 0,hu.eventually_gt_atTop A,
    eventually_gt_atTop 0] with n hl hu' hn
  have hh : A < (log n)^(b-a) := hu'
  refine (mul_lt_mul_of_pos_right hh (by positivity : 0 < √n * (log n)^a)).trans_eq ?_
  rw [mul_left_comm,← rpow_add hl,sub_add_cancel]

private theorem vanish_of_tails {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (ht : ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, p n ≤ 2/t) :
    Tendsto p atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht (4/ε) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp n)]
  refine hn.trans_lt ?_
  rw [div_div_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 4)]
  linarith

theorem CenteredWalk.abp_upper (h : CenteredWalk X μ) (ha : 3/2 < a) :
    Tendsto (fun n : ℕ => μ.real {ω | √n * (log n)^a < (lis n (sample X ω):ℝ)})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨C,_,hb⟩ := h.sharp_probability_upper
  refine vanish_of_tails (fun _ => measureReal_nonneg) fun t ht => ?_
  filter_upwards [hb,separate_scales ha (t*C)] with n hu hs
  rw [mul_assoc] at hs
  exact (measureReal_mono (fun _ hω => (hs.trans hω).le)).trans
    ((hu t ht).trans (div_le_div_of_nonneg_right (by norm_num) ht.le))

theorem SimpleWalk.abp_lower (h : SimpleWalk X μ) (ha : a < 3/2) :
    Tendsto (fun n : ℕ => μ.real {ω | (lis n (sample X ω):ℝ) ≤ √n * (log n)^a})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨c,hc,hb⟩ := h.probability_lower
  refine vanish_of_tails (fun _ => measureReal_nonneg) fun t ht => ?_
  filter_upwards [hb,separate_scales ha (t/c)] with n hu hs
  have hl : √n * (log n)^a < c * target n / t := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hs
    rw [lt_div_iff₀ ht,mul_comm _ t,mul_comm c]
    exact hs
  exact (measureReal_mono (fun _ hω => lt_of_le_of_lt hω hl)).trans (hu t ht)

end KiwiLean.P5a
