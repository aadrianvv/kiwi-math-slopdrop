module

public import KiwiLean.P16a.DenseSecond

/-! A uniform estimate in the central range of the logarithmic deficit. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

/-- In this range the logarithm of the deficit is comparable to the
iterated logarithm of the ambient cutoff. -/
theorem global_range :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      L^(1/3:ℝ) ≤ U → U ≤ L^(2/3:ℝ) →
      max J (U/log (2+U/J)) ≤ 100 * (f (π n+t) n:ℝ) ∧ U/log U ≤ (f (π n+t) n:ℝ) := by
  have hj : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, hj.eventually_ge_atTop 2000,
    hj.eventually (Dense.eventually_log_linear (by norm_num : (0:ℝ) < 1/6))]
    with n hn hJ hj'
  intro t ht _ L J U h₁ h₂
  change 2000 ≤ J at hJ
  change log J ≤ 1/6 * J at hj'
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hL : 0 < L := log_pos hn'
  have hJ' : 0 < J := by linarith
  have hU : 0 < U := (rpow_pos_of_pos hL (1/3)).trans_le h₁
  have hlo := log_le_log (rpow_pos_of_pos hL _) h₁
  have hhi := log_le_log hU h₂
  rw [log_rpow hL] at hlo hhi
  change 1/3 * J ≤ log U at hlo
  change log U ≤ 2/3 * J at hhi
  have hq : 1 ≤ log U := by linarith
  have hq' := zero_lt_one.trans_le hq
  have hu : 1 ≤ U := by linarith [log_le_sub_one_of_pos hU]
  have hJU : J * log U ≤ U := by
    apply (log_le_log_iff (by positivity) hU).mp
    rw [log_mul hJ'.ne' hq'.ne']
    linarith [log_le_log hq' (show log U ≤ J by linarith)]
  have hul : 2*U ≤ L := by
    apply (log_le_log_iff (by positivity) hL).mp
    rw [log_mul (by norm_num) hU.ne']
    change log 2 + log U ≤ J
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hf : U/log U ≤ (f (π n+t) n:ℝ) := by
    have hc : log 64 ≤ 63 := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]
    have hb : (1-3/4:ℝ)*4*U/log U ≤ (f (π n+t) n:ℝ) := by
      refine Second.finite_estimate hn' (by exact_mod_cast ht) rfl hu hq hul
        (δ := 1/4) (by norm_num) le_rfl (by norm_num) ?_ ?_ ?_
      · linarith
      · change log 64 + J ≤ 1/4/2 * U
        linarith [mul_le_mul_of_nonneg_left (by linarith : 16 ≤ log U) hJ'.le]
      · linarith [mul_le_mul_of_nonneg_right hJ hq'.le]
    norm_num at hb
    exact hb
  refine ⟨max_le ?_ ?_, hf⟩
  · have := (le_div_iff₀ hq').mpr hJU
    linarith
  · have hg : log U / 2 ≤ log (2+U/J) := by
      have h := log_le_log (show 0 < U/J by positivity) (show U/J ≤ 2+U/J by linarith)
      rw [log_div hU.ne' hJ'.ne'] at h
      linarith
    have h₃ : U/log (2+U/J) ≤ 2*(U/log U) := by
      rw [div_le_iff₀ (by linarith : 0 < log (2+U/J))]
      rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hq']
      linarith [mul_le_mul_of_nonneg_left hg hU.le]
    linarith [Nat.cast_nonneg (α := ℝ) (f (π n+t) n)]

end KiwiLean.P16a
