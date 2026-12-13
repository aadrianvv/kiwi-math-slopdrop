module

public import KiwiLean.P16a.GlobalLower
public import Mathlib.NumberTheory.Chebyshev

/-! Comparing the two logarithmic losses at the cubic cutoff. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

/-- Use the smaller of the logarithm of the global scale and the loss
from the ratio of the excess to the pool of primes below the cube root. -/
noncomputable def globalLoss (n t : ℕ) : ℝ :=
  min (log (globalScale n t)) (log (2+(t:ℝ)/(π ⌊(n:ℝ)^(1/3:ℝ)⌋₊:ℝ)))

private theorem loss_cutoff :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      log t + log (log n) - log n/3 - 11 ≤
        log (2+(t:ℝ)/(π ⌊(n:ℝ)^(1/3:ℝ)⌋₊:ℝ)) := by
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,
    hw.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    eventually_rpow_le_primeCounting (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/3)]
    with n hn hc hp t ht
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hl := log_pos hn'
  have ht₀ : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let W := (n:ℝ)^(1/3:ℝ)
  let P := (π ⌊W⌋₊:ℝ)
  have hp₀ : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hw₀ : 0 < W := by unfold W; positivity
  have he : log W = 1/3 * log n := log_rpow hn₀ _
  have hx : P ≤ 12*W/log n := by
    change P ≤ (log 4+1)*W/log W at hc
    refine hc.trans ?_
    rw [he, div_le_div_iff₀ (by positivity) hl]
    have := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (mul_pos hw₀ hl).le
    linarith
  have h := log_le_log hp₀ hx
  rw [log_div (by positivity) hl.ne', log_mul (by norm_num) hw₀.ne', he] at h
  refine le_trans ?_ (log_le_log (div_pos ht₀ hp₀)
    (le_add_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)))
  rw [log_div ht₀.ne' hp₀.ne']
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]

private theorem loss_scale {n t : ℕ} (hn : 1 < n) (ht : 1 ≤ t) (ht' : t ≤ n)
    (hl : 100000 ≤ log n) (hj : 100 ≤ log (log n)) :
    0 < globalScale n t ∧ 1/2 ≤ log (globalScale n t) ∧ log (globalScale n t) ≤ log n ∧
      (log t ≤ 0.505*log n → log n/10 ≤ log (globalScale n t)) := by
  let L := log n
  let J := log L
  let U := log ((n:ℝ)/t)
  let d := shiftedExponent n t
  change 100000 ≤ L at hl
  change 100 ≤ J at hj
  have hL : 0 < L := by linarith
  have hJ : 0 < J := by linarith
  have hJ' : J ≤ L/100 := by
    have h := log_le_sub_one_of_pos (show 0 < L/200 by positivity)
    rw [log_div hL.ne' (by norm_num)] at h
    unfold J
    linarith only [h,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200)]
  have hg : J ≤ globalScale n t := (le_max_left _ _).trans (le_max_left _ _)
  have hd : 0 ≤ d := mul_nonneg hL.le (B_nonneg _)
  have hd' : d ≤ L/2 :=
    (mul_le_mul_of_nonneg_left (B_le_half _) hL.le).trans_eq (by ring)
  refine ⟨hJ.trans_le hg, (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
    (log_le_log (by norm_num) ((by linarith : 2 ≤ J).trans hg)),?_,?_⟩
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
    have ht₀ := zero_lt_one.trans_le ht₁
    have hu : 0 ≤ U := log_nonneg ((one_le_div ht₀).mpr (by exact_mod_cast ht'))
    have hu' : U ≤ L := log_le_log (div_pos hn' ht₀) (div_le_self hn'.le ht₁)
    have hw : 1/2 ≤ log (2+U/J) := (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity)))
    have he : 2*L ≤ exp L := by
      have hh := pow_div_factorial_le_exp L hL.le 2
      norm_num [Nat.factorial] at hh
      nlinarith only [hh,hl]
    refine (log_le_iff_le_exp (hJ.trans_le hg)).mpr (max_le
      (max_le (by change J ≤ exp L; linarith) ?_) ?_)
    · exact (div_le_div_of_nonneg_left hu (by norm_num) hw).trans (by linarith)
    exact (div_le_self (exp_pos d).le (by linarith : 1 ≤ 1+d)).trans
      (exp_le_exp.mpr (by change d ≤ L; linarith))
  · intro h
    have hv : min 1 ((log t+J)/L) ≤ 0.52 := (min_le_right _ _).trans
      ((div_le_iff₀ hL).mpr (by change log t ≤ 0.505*L at h; linarith))
    have hb := mul_le_mul_of_nonneg_left (antitone_B hv) hL.le
    rw [B_eq_three (by norm_num : (7:ℝ)/15 ≤ 0.52) (by norm_num)] at hb
    have hd₁ : L/8 ≤ d := by
      change L*(2/3-0.52) ≤ d at hb
      linarith
    have hh := log_le_log (show 0 < exp d/(1+d) by positivity)
      (show exp d/(1+d) ≤ globalScale n t from le_max_right _ _)
    rw [log_div (exp_pos _).ne' (by positivity), log_exp] at hh
    have hc : log (1+d) ≤ J := log_le_log (by positivity) (show 1+d ≤ L by linarith)
    change L/10 ≤ _
    linarith only [hh,hc,hJ',hd₁,hl]

/-- Uniform comparison with the loss used on each side of the
transition between the two upper bounds. -/
theorem global_loss :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let D := log t+J-L/3
      1/2 ≤ globalLoss n t ∧ 0 < globalScale n t ∧
        (0.505*L ≤ log t → log (globalScale n t) ≤ 10*globalLoss n t) ∧
        (log t ≤ 0.505*L → D ≥ 10^8 → D ≤ 100*globalLoss n t) := by
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp hL
  filter_upwards [loss_cutoff,eventually_gt_atTop 1,hL.eventually_ge_atTop 100000,
    hJ.eventually_ge_atTop 100] with n hc hn hl hj t ht ht' L J D
  obtain ⟨hg,hg₁,hg₂,hg₃⟩ := loss_scale hn ht ht' hl hj
  let R := log (2+(t:ℝ)/(π ⌊(n:ℝ)^(1/3:ℝ)⌋₊:ℝ))
  have hr : D-11 ≤ R := hc t ht
  have hr₁ : 1/2 ≤ R := (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
    (log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity)))
  change 100000 ≤ L at hl
  change 100 ≤ J at hj
  change log (globalScale n t) ≤ L at hg₂
  refine ⟨le_min hg₁ hr₁,hg,?_,?_⟩
  · intro h
    have h' : L/10 ≤ R := by unfold D at hr; linarith
    apply (div_le_iff₀' (by norm_num : (0:ℝ) < 10)).mp
    exact le_min (by linarith) (by linarith)
  · intro h hD
    have h' : L/10 ≤ log (globalScale n t) := hg₃ h
    have hj' : J ≤ L := by unfold J; linarith [log_le_sub_one_of_pos (by linarith : 0 < L)]
    have hd : D ≤ 2*L := by unfold D; linarith
    apply (div_le_iff₀' (by norm_num : (0:ℝ) < 100)).mp
    exact le_min (by linarith) (by linarith)

end KiwiLean.P16a
