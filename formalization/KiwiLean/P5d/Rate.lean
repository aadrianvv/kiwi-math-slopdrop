import Mathlib

/-! A fixed-shift recurrence gives a logarithmic growth exponent. The
shift-dependent starting point can vary arbitrarily with the shift.
No uniformly quantitative central limit theorem is used. -/
namespace KiwiLean.P5d
open Filter Finset Real
open scoped Topology
noncomputable section

def rate (s : ℕ → ℝ) (n : ℕ) := logb 2 (s n) / (n:ℝ)
def inflated (s : ℕ → ℝ) (k : ℕ) := 55 * s k * ((k:ℝ)+1)
def rateInf (s : ℕ → ℝ) := sInf (Set.range fun k : ℕ ↦ rate (inflated s) (k+1))

def WindowUpper (s t : ℕ → ℝ) :=
  ∀ k : ℕ, ∀ᶠ n in atTop, t (k+n) ≤ inflated s k * t n

variable {s t : ℕ → ℝ} {k : ℕ} {r c : ℝ}

private theorem bounded_shift {g : ℕ → ℝ} (hk : 0 < k)
    (h : ∀ᶠ n in atTop, g (k+n) ≤ g n) : ∃ C : ℝ, ∀ n : ℕ, g n ≤ C := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨∑ j ∈ range (k+M), |g j|,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k+M
    · exact (le_abs_self _).trans (single_le_sum (fun j _ ↦ abs_nonneg (g j))
        (mem_range.mpr hn))
    have hh := hM (n-k) (by omega)
    rw [Nat.add_sub_of_le (by omega : k ≤ n)] at hh
    exact hh.trans (ih (n-k) (by omega))

theorem rate_upper_fixed (ht : ∀ n, 1 ≤ t n) (hk : 0 < k) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, t (k+n) ≤ r*t n)
    (hc : logb 2 r / k < c) : ∀ᶠ n in atTop, rate t n < c := by
  let q := logb 2 r / k
  let g (n : ℕ) := logb 2 (t n) - q*n
  have he : q*(k:ℝ) = logb 2 r := div_mul_cancel₀ _ (by positivity)
  have hg : ∀ᶠ n in atTop, g (k+n) ≤ g n := by
    filter_upwards [h] with n hn
    have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (zero_lt_one.trans_le (ht _)) hn
    rw [logb_mul hr.ne' (zero_lt_one.trans_le (ht n)).ne'] at hh
    unfold g
    rw [Nat.cast_add]
    linarith only [hh,he]
  obtain ⟨C,hC⟩ := bounded_shift hk hg
  have hzero : Tendsto (fun n : ℕ ↦ C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hzero.eventually_lt_const (show 0 < c-q from sub_pos.mpr hc)] with n hn hsmall
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh : logb 2 (t n) - q*n ≤ C := hC n
  exact (div_lt_iff₀ hp).mpr (by linarith only [hh,(div_lt_iff₀ hp).mp hsmall])

theorem WindowUpper.eventually_lt (h : WindowUpper s t)
    (hs : ∀ n, 1 ≤ s n) (ht : ∀ n, 1 ≤ t n) (hc : rateInf s < c) :
    ∀ᶠ n in atTop, rate t n < c := by
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hc
  have hp : 0 < s (j+1) := zero_lt_one.trans_le (hs _)
  exact rate_upper_fixed ht (Nat.succ_pos j) (by unfold inflated; positivity) (h (j+1)) hj

theorem rateInf_le (hs : ∀ n, 1 ≤ s n) (hk : 0 < k) :
    rateInf s ≤ rate (inflated s) k := by
  have hb : BddBelow (Set.range fun k : ℕ ↦ rate (inflated s) (k+1)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply logb_nonneg (by norm_num : (1:ℝ) < 2)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (hs _)) (by simp; positivity)
  exact csInf_le hb ⟨k-1,congrArg (rate (inflated s)) (show k-1+1 = k by omega)⟩

theorem rateInf_finite_bound (hs : ∀ n, 1 ≤ s n) (hk : 0 < k) :
    rateInf s ≤ rate s k + (logb 2 110 + logb 2 k)/k := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs' := zero_lt_one.trans_le (hs k)
  have hle : inflated s k ≤ s k * (110*k) := by
    unfold inflated
    linarith only [mul_le_mul_of_nonneg_left hk' hs'.le]
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show 0 < inflated s k by unfold inflated; positivity) hle
  rw [logb_mul hs'.ne' (by positivity),logb_mul (by norm_num : (110:ℝ) ≠ 0) hp.ne'] at hl
  refine (rateInf_le hs hk).trans ?_
  unfold rate
  rw [← add_div]
  exact div_le_div_of_nonneg_right hl hp.le

theorem WindowUpper.tendsto_self (h : WindowUpper s s) (hs : ∀ n, 1 ≤ s n) :
    Tendsto (rate s) atTop (𝓝 (rateInf s)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ hc ↦ h.eventually_lt hs hs hc⟩
  intro c hc
  have h₁ : Tendsto (fun n : ℕ ↦ logb 2 110 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ ↦ logb 2 (n:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun n : ℕ ↦ (logb 2 110 + logb 2 n) / n) atTop (𝓝 0) := by
    simpa only [add_div,add_zero] using h₁.add h₂
  filter_upwards [eventually_gt_atTop 0,h₃.eventually_lt_const (sub_pos.mpr hc)] with n hn hh
  linarith only [rateInf_finite_bound hs hn,hh]

theorem WindowUpper.limsup_le (h : WindowUpper s t) (hs : ∀ n, 1 ≤ s n)
    (ht : ∀ n, 1 ≤ t n) : limsup (rate t) atTop ≤ rateInf s := by
  have hhi : IsBoundedUnder (· ≤ ·) atTop (rate t) :=
    ⟨_,eventually_map.mpr ((h.eventually_lt hs ht (lt_add_one _)).mono (fun _ hx ↦ hx.le))⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop (rate t) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (fun n ↦
      div_nonneg (logb_nonneg (by norm_num : (1:ℝ) < 2) (ht n)) (Nat.cast_nonneg _)))⟩
  refine (limsup_le_iff hlo.isCoboundedUnder_le hhi).mpr ?_
  exact fun _ hc ↦ h.eventually_lt hs ht hc

#print axioms rateInf_finite_bound
#print axioms WindowUpper.tendsto_self
#print axioms WindowUpper.limsup_le
end
end KiwiLean.P5d
