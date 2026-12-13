module

public import KiwiLean.P16a.DenseTail

/-! Discard the upper tail of the prime-factor count before forming
singletons and pairs. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Finset Real

/-- At the threshold (J+log J)/2 the two scales coincide up to a constant.
For larger d, the excess in d absorbs the change in log d. -/
private lemma threshold {L J d : ℝ} (hl : 0 < L) (hJ : J = log L)
    (hj : 10 ≤ J) (hd : (J+log J)/2 ≤ d) :
    √(L*d) ≤ exp (d+10000) * J / d := by
  have hj' : 0 < J := by linarith
  have hd' : 0 < d := by linarith only [hd,hj,log_nonneg (by linarith : 1 ≤ J)]
  have he : d/J ≤ 1 + 2/3*(d-(J+log J)/2) := by
    rw [div_le_iff₀ hj']
    linarith only [log_le_sub_one_of_pos hj',
      mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ J-3/2)]
  have h := log_le_sub_one_of_pos (div_pos hd' hj')
  rw [log_div hd'.ne' hj'.ne'] at h
  rw [← log_le_log_iff (by positivity) (by positivity), log_sqrt (by positivity),
    log_mul hl.ne' hd'.ne',log_div (by positivity) hd'.ne',log_mul (by positivity) hj'.ne',
    log_exp]
  linarith only [h,he,hJ]

private lemma tail_cost {L J d U S : ℝ} (hl : 0 < L) (hJ : J = log L)
    (hj : 10 ≤ J) (hd : (J+log J)/2 ≤ d) (hu : U-J ≤ 3*√(L*d)) (hs : S ≤ 10*J) :
    U + log 10 + (exp (J/4)-1)*S ≤
      (10^10*exp (d+10000)/d/2)*log (exp (J/4)) := by
  have hj' : 0 < J := by linarith
  have hd' : 1 ≤ d := by linarith only [hd,hj,log_nonneg (by linarith : 1 ≤ J)]
  have hd₀ := zero_lt_one.trans_le hd'
  have hz : 1 ≤ exp (J/4) := one_le_exp_iff.mpr (by positivity)
  have he : exp (J/4)*J ≤ 4*√(L*d) := by
    calc
      _ ≤ exp (J/4)*(4*exp (J/4)) := mul_le_mul_of_nonneg_left
        (by linarith only [add_one_le_exp (J/4)]) (exp_pos _).le
      _ = 4*√L := by
        rw [mul_left_comm,← exp_add,show J/4 + J/4 = J/2 by ring,exp_half,hJ,exp_log hl]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (le_mul_of_one_le_right hl.le hd')) (by norm_num)
  have hcost : U + log 10 + (exp (J/4)-1)*S ≤ 100*√(L*d) := by
    linarith only [hu,he,le_mul_of_one_le_left hj'.le hz,hj,log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 10),mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hz)]
  rw [log_exp]
  refine hcost.trans ((mul_le_mul_of_nonneg_left (threshold hl hJ hj hd)
    (by norm_num : (0:ℝ) ≤ 100)).trans ?_)
  field_simp
  norm_num

theorem labels_tail :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      ∀ d : ℝ, (J+log J)/2 ≤ d → U-J ≤ 3*√(L*d) →
        (#{x ∈ Icc 1 n | 10^10*exp (d+10000)/d/2 < (x.primeFactors.card:ℝ)}:ℝ)
          ≤ (t:ℝ)/10 := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hL.eventually_gt_atTop 0,(tendsto_log_atTop.comp hL).eventually_ge_atTop 10,
    eventually_prime_inverse_sum] with n hl hj hs
  intro t ht htn L J U d hd hu
  change 10 ≤ J at hj
  have hz : 1 < exp (J/4) := one_lt_exp_iff.mpr (by linarith)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (DenseTail.moment_tail ht (ht.trans htn) (Nat.primesLE n) hz
      (tail_cost hl rfl hj hd hu hs))
  intro x hx
  obtain ⟨hxn,hsz⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxn,?_⟩
  rw [inter_eq_left.mpr (primeFactors_subset Subset.rfl hxn)]
  exact hsz

end KiwiLean.P16a.Tilted
