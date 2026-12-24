import KiwiLean.P5e.MeanFloor

/-! A strict almost-sure bound for the optimal closed-cell count on
one dyadic subsequence forces a strict bound for the expectation exponent. -/
namespace KiwiLean.P5e
open MeasureTheory KiwiLean.P5d Filter Real
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d R : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {c : ℝ} (H : BrownianMesh X μ B)
include H

theorem growth_of_half (hR : 1 < R) (hd : ∃ k : ℕ, R = 2^k)
    (hc : c < log (R:ℝ)) (hg : 1/2 ≤ gamma B) :
    ∃ b > c, ∀ᶠ n : ℕ in atTop, exp (b*n) ≤ cellMean ((R^n)^2) B := by
  obtain ⟨k,hk⟩ := hd
  have hp := log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have he : log (R:ℝ) = k*log 2 := by rw [hk,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have hk' : 0 < k := Nat.pos_of_ne_zero fun hz ↦ by simp [hk,hz] at hR
  obtain ⟨z,hz,hz'⟩ := exists_between (show c/(2*log (R:ℝ)) < 1/2 from
    (div_lt_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨z*(2*log (R:ℝ)),(div_lt_iff₀ (by positivity)).mp hz,?_⟩
  have hh : Tendsto (fun n : ℕ ↦ k*n*2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun n ↦ le_trans (Nat.le_mul_of_pos_left n hk') (by omega)) tendsto_id
  filter_upwards [hh.eventually (H.exponent.eventually_const_lt (hz'.trans_le hg)),
    eventually_gt_atTop 0] with n hn hn'
  have hm := zero_lt_one.trans_le (a_ge_one B (k*n*2))
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ht : z*((k*n*2:ℕ):ℝ)*log 2 < log (a B (k*n*2)) :=
    (lt_div_iff₀ hl).mp ((lt_div_iff₀ (by positivity : 0 < ((k*n*2:ℕ):ℝ))).mp hn)
  have hi : z*(2*log (R:ℝ))*n ≤ log (a B (k*n*2)) := by
    rw [he]
    push_cast at ht
    linarith only [ht]
  refine (le_trans (exp_le_exp.mpr hi) (exp_log hm).le).trans_eq ?_
  rw [P5d.a,hk,pow_mul,pow_mul]

theorem gamma_lt_half_of_counts (hR : 1 < R) (hd : ∃ k : ℕ, R = 2^k)
    (hc : c < log (R:ℝ))
    (h : ∀ᵐ w ∂(B : Measure (WalkPath d)), ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (P5d.count ((R^n)^2) w:ℝ) ≤ K * exp (c*n)) : gamma B < 1/2 := by
  by_contra! hg
  obtain ⟨b,hb,hb'⟩ := growth_of_half H hR hd hc hg
  have hr := Nat.zero_lt_of_lt hR
  refine no_collapse H (fun n ↦ (R^n)^2) (fun n ↦ by positivity) ?_
  filter_upwards [h] with w hw
  obtain ⟨K,hK,ht⟩ := hw
  have hh : Tendsto (fun n : ℕ ↦ K*exp (-((b-c)*n))) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ ↦ (b-c)*n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hb)
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul K
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [hb'] with n hn
    exact div_nonneg (Nat.cast_nonneg _) ((exp_pos _).le.trans hn)
  filter_upwards [hb',ht] with n hn hm
  refine (div_le_div₀ (by positivity) hm (exp_pos _) hn).trans_eq ?_
  rw [mul_div_assoc,← exp_sub,show c*(n:ℝ)-b*n = -((b-c)*n) by ring]

#print axioms gamma_lt_half_of_counts
end
end KiwiLean.P5e