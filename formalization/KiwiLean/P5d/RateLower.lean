import KiwiLean.P5d.RateTransfer

/-! Lower growth estimates with arbitrary fixed-shift onsets.
The polynomial and horizon comparisons have no probabilistic hypotheses. -/
namespace KiwiLean.P5d
open Filter Real
open scoped Topology
noncomputable section

def RateLower (s : ℕ → ℝ) (γ : ℝ) :=
  ∀ c : ℝ, c < γ → ∀ᶠ n in atTop, c < rate s n

variable {s t : ℕ → ℝ} {γ r c : ℝ} {k : ℕ}

theorem rate_lower_fixed (hs : ∀ n, 1 ≤ s n) (hk : 0 < k) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, r*s n ≤ s (k+n))
    (hc : c < logb 2 r / k) : ∀ᶠ n in atTop, c < rate s n := by
  let q := logb 2 r / k
  have he : q*(k:ℝ) = logb 2 r := div_mul_cancel₀ _ (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let C := |q| * ((k+M:ℕ):ℝ)
  have hC (n : ℕ) : q*n ≤ C + logb 2 (s n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < k+M
      · have hb : q*n ≤ C :=
          mul_le_mul (le_abs_self q) (Nat.cast_le.mpr hn.le) (Nat.cast_nonneg _) (abs_nonneg _)
        exact hb.trans (le_add_of_nonneg_right
          (logb_nonneg (by norm_num : (1:ℝ) < 2) (hs n)))
      have hp := zero_lt_one.trans_le (hs (n-k))
      have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (mul_pos hr hp) (hM (n-k) (by omega))
      rw [logb_mul hr.ne' hp.ne',Nat.add_sub_of_le (by omega : k ≤ n)] at hh
      have h₁ := ih (n-k) (by omega)
      rw [Nat.cast_sub (by omega : k ≤ n)] at h₁
      linarith only [h₁,hh,he]
  have hzero : Tendsto (fun n : ℕ ↦ C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hzero.eventually_lt_const (show 0 < q-c from sub_pos.mpr hc)] with n hn hsmall
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  exact (lt_div_iff₀ hp).mpr (by linarith only [hC n,(div_lt_iff₀ hp).mp hsmall])

theorem RateLower.polynomial (h : RateLower s γ)
    (hs : ∀ n, 1 ≤ s n) (ht : ∀ n, 1 ≤ t n)
    (hb : ∀ᶠ m in atTop, s m ≤ 56*(m:ℝ)*t m) : RateLower t γ := by
  have h₁ : Tendsto (fun n : ℕ ↦ logb 2 56 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ ↦ logb 2 (n:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun n : ℕ ↦ (logb 2 56 + logb 2 n) / n) atTop (𝓝 0) := by
    simpa only [add_div,add_zero] using h₁.add h₂
  intro c hc
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hc
  filter_upwards [hb,h b hb₂,h₃.eventually_lt_const (sub_pos.mpr hb₁),eventually_gt_atTop 0]
    with n hn hr he hp
  have ht' := zero_lt_one.trans_le (ht n)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (zero_lt_one.trans_le (hs n)) hn
  rw [logb_mul (by positivity) ht'.ne',logb_mul (by norm_num : (56:ℝ) ≠ 0)
    (by positivity : (n:ℝ) ≠ 0)] at hl
  have hh := div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)
  rw [add_div] at hh
  unfold rate at hr ⊢
  linarith only [hr,he,hh]

theorem RateLower.mono (h : RateLower s γ) (hs : ∀ n, 1 ≤ s n)
    (hb : ∀ n, s n ≤ t n) : RateLower t γ := by
  intro c hc
  filter_upwards [h c hc] with n hn
  exact hn.trans_le (div_le_div_of_nonneg_right
    (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le (hs n)) (hb n))
    (Nat.cast_nonneg n))

theorem all_horizons_lower (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    (hm : Monotone s) (h : RateLower (fun m ↦ s (2^m)) γ) (c : ℝ) (hc : c < γ) :
    ∀ᶠ n in atTop, c < log (s n) / log n := by
  by_cases hc₀ : c < 0
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact hc₀.trans_le (div_nonneg (log_nonneg (hs n hn)) (log_nonneg (by exact_mod_cast hn)))
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hc
  have hzero : Tendsto (fun j : ℕ ↦ c/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h b hb₂)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hzero.eventually_lt_const (sub_pos.mpr hb₁))
  filter_upwards [eventually_ge_atTop (2^(M+J+1):ℕ),eventually_gt_atTop 1] with n hn hn'
  let j := Nat.log 2 n
  have hj : M+J+1 ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hhi : logb 2 n ≤ (j:ℝ)+1 := by
    have hu := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by positivity : (0:ℝ) < n)
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le :
        (n:ℝ) ≤ (2:ℝ)^(j+1))
    rw [logb_pow,show logb 2 2 = 1 from div_self
      (log_pos (by norm_num : (1:ℝ) < 2)).ne',mul_one,Nat.cast_succ] at hu
    exact hu
  have hle : logb 2 (s (2^j)) ≤ logb 2 (s n) :=
    logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (zero_lt_one.trans_le (hs _ (by positivity)))
      (hm (Nat.pow_log_le_self 2 (by omega)))
  have hb : b*j < logb 2 (s (2^j)) := (lt_div_iff₀ hp).mp (hM j (by omega))
  have hsmall := (div_lt_iff₀ hp).mp (hJ j (by omega))
  have he : log (s n) / log n = logb 2 (s n) / logb 2 n := by
    unfold logb
    rw [div_div_div_cancel_right₀ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have hn₂ : 0 < logb 2 n := logb_pos (by norm_num) (by exact_mod_cast hn')
  rw [he]
  exact (lt_div_iff₀ hn₂).mpr (by
    linarith only [hle,hb,hsmall,mul_le_mul_of_nonneg_left hhi (le_of_not_gt hc₀)])

theorem all_horizons_limit (hγ : 0 ≤ γ) (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    (hm : Monotone s) (hu : RateUpper (fun m ↦ s (2^m)) γ)
    (hl : RateLower (fun m ↦ s (2^m)) γ) :
    Tendsto (fun n : ℕ ↦ log (s n) / log n) atTop (𝓝 γ) :=
  tendsto_order.mpr ⟨all_horizons_lower hs hm hl,all_horizons_upper hγ hs hm hu⟩

#print axioms rate_lower_fixed
#print axioms all_horizons_limit
end
end KiwiLean.P5d
