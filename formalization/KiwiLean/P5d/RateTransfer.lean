import KiwiLean.P5d.Rate
import KiwiLean.P5d.TailMoment

/-! Geometric tails and dyadic interpolation for upper exponents.
No independence between different horizons is required. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

def RateUpper (s : ℕ → ℝ) (γ : ℝ) :=
  ∀ c : ℝ, γ < c → ∀ᶠ m in atTop, rate s m < c

variable {s : ℕ → ℝ} {γ : ℝ}

theorem RateUpper.limsup_le (h : RateUpper s γ) (hs : ∀ m, 1 ≤ s m) :
    limsup (rate s) atTop ≤ γ := by
  have hh : IsBoundedUnder (· ≤ ·) atTop (rate s) :=
    ⟨_,eventually_map.mpr ((h _ (lt_add_one _)).mono (fun _ hx ↦ hx.le))⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop (rate s) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (fun n ↦
      div_nonneg (logb_nonneg (by norm_num : (1:ℝ) < 2) (hs n)) (Nat.cast_nonneg _)))⟩
  exact (limsup_le_iff hl.isCoboundedUnder_le hh).mpr
    (fun c hc ↦ h c hc)

theorem rateInf_nonneg (hs : ∀ n, 1 ≤ s n) : 0 ≤ rateInf s := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply logb_nonneg (by norm_num : (1:ℝ) < 2)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (hs _)) (by simp; positivity)

theorem RateUpper.polynomial {t : ℕ → ℝ} (h : RateUpper s γ)
    (hs : ∀ n, 1 ≤ s n) (ht : ∀ n, 1 ≤ t n)
    (hb : ∀ᶠ m in atTop, t m ≤ 3*m*s m) : RateUpper t γ := by
  have h₁ : Tendsto (fun n : ℕ ↦ logb 2 3 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ ↦ logb 2 (n:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun n : ℕ ↦ (logb 2 3 + logb 2 n) / n) atTop (𝓝 0) := by
    simpa only [add_div,add_zero] using h₁.add h₂
  intro c hc
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hc
  filter_upwards [hb,h b hb₁,h₃.eventually_lt_const (sub_pos.mpr hb₂),eventually_gt_atTop 0]
    with n hn hr he hp
  have hs' := zero_lt_one.trans_le (hs n)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (zero_lt_one.trans_le (ht n)) hn
  rw [logb_mul (by positivity) hs'.ne',logb_mul (by norm_num : (3:ℝ) ≠ 0)
    (by positivity : (n:ℝ) ≠ 0)] at hl
  refine (div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)).trans_lt ?_
  rw [add_div]
  unfold rate at hr
  linarith only [hr,he]

private theorem ratio_eq (x y : ℝ) : log x / log y = logb 2 x / logb 2 y := by
  unfold logb
  rw [div_div_div_cancel_right₀ (log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem all_horizons_upper (hγ : 0 ≤ γ) (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    (hm : Monotone s) (h : RateUpper (fun m ↦ s (2^m)) γ) (c : ℝ) (hc : γ < c) :
    ∀ᶠ n in atTop, log (s n) / log n < c := by
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hc
  have hzero : Tendsto (fun j : ℕ ↦ b/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h b hb₁)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hzero.eventually_lt_const (sub_pos.mpr hb₂))
  filter_upwards [eventually_ge_atTop (2^(M+J+1):ℕ)] with n hn
  let j := Nat.log 2 n
  have hn' := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(M+J+1)) hn
  have hj : M+J+1 ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hlo : (j:ℝ) ≤ logb 2 n := by
    have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by positivity : 0 < (2:ℝ)^j)
      (by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne' : (2:ℝ)^j ≤ n)
    rw [logb_pow,show logb 2 2 = 1 from div_self
      (log_pos (by norm_num : (1:ℝ) < 2)).ne',mul_one] at hl
    exact hl
  have hhi := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le (hs n hn'))
    (hm (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  have hb : logb 2 (s (2^(j+1))) < b*((j:ℝ)+1) := by
    have hu := hM (j+1) (by omega)
    change logb 2 (s (2^(j+1))) / ((j+1:ℕ):ℝ) < b at hu
    push_cast at hu
    exact (div_lt_iff₀ (by positivity)).mp hu
  have hsmall := (div_lt_iff₀ hp).mp (hJ j (by omega))
  change logb 2 (s n) ≤ logb 2 (s (2^(j+1))) at hhi
  rw [ratio_eq]
  exact (div_lt_iff₀ (hp.trans_le hlo)).mpr (by
    linarith only [hhi,hb,hsmall,mul_le_mul_of_nonneg_left hlo (hγ.trans hc.le)])

theorem all_horizons_limsup (hγ : 0 ≤ γ) (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    (hm : Monotone s) (h : RateUpper (fun m ↦ s (2^m)) γ) :
    limsup (fun n : ℕ ↦ log (s n) / log n) atTop ≤ γ := by
  let f (n : ℕ) := log (s n) / log n
  have hub : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨_,eventually_map.mpr ((all_horizons_upper hγ hs hm h _ (lt_add_one _)).mono
      (fun _ hx ↦ hx.le))⟩
  have hlb : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨0,eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (log_nonneg (hs n hn)) (log_nonneg (by exact_mod_cast hn))
  exact (limsup_le_iff hlb.isCoboundedUnder_le hub).mpr (fun c hc ↦
    all_horizons_upper hγ hs hm h c hc)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℕ}

theorem ae_geometric_upper (hg : ∀ n, Geometric μ (Z n) (tailWidth (s n)))
    (hs : ∀ n, 1 ≤ s n) (hz : ∀ n ω, 0 < Z n ω) (h : RateUpper s γ) :
    ∀ᵐ ω ∂μ, RateUpper (fun n ↦ (Z n ω:ℝ)) γ := by
  let E (n : ℕ) := {ω | n*tailWidth (s n) ≤ Z n ω}
  have hh : Summable (fun n ↦ μ.real (E n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ hg n n)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hh
  simp only [ofReal_measureReal (measure_ne_top μ _)] at he
  have hf : (∑' n, μ (E n)) ≠ ⊤ := by rw [← he]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hf] with ω hω
  apply h.polynomial hs (fun n ↦ by exact_mod_cast (show 1 ≤ Z n ω from hz n ω))
  filter_upwards [hω] with n hn
  have hb : Z n ω < n*tailWidth (s n) := lt_of_not_ge hn
  have hu := mul_le_mul_of_nonneg_left (tailWidth_bound (hs n)) (Nat.cast_nonneg n)
  have hl : (Z n ω:ℝ) ≤ (n:ℝ)*(tailWidth (s n):ℝ) := by exact_mod_cast hb.le
  linarith only [hl,hu]

#print axioms all_horizons_limsup
#print axioms ae_geometric_upper
end
end KiwiLean.P5d
