module

public import KiwiLean.P16a.Exponent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Selection and size estimates for the uniformity of the support family. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real

/-- On the part of the exponent curve governed by uniform supports,
the neighboring crossings give two-sided bounds for the prime scale. -/
theorem global_parameters {n t : ℕ} (hn : 1 < n) (_ht : 1 ≤ t)
    (hv : 7/15 ≤ (log t + log (log n)) / log n)
    (hv' : (log t + log (log n)) / log n < 1) :
    let L := log n
    let J := log L
    let d := L * B ((log t + J)/L)
    ∃ r : ℕ, 3 ≤ r ∧
      let μ := L/r
      (r:ℝ)*μ = L ∧ L - log t = μ + J + ((r:ℝ)-2)*d ∧
      ((r:ℝ)-4/3)*d ≤ μ ∧ μ ≤ ((r:ℝ)+1)*d := by
  intro L J d
  let v := (log t + J)/L
  have hL : 0 < L := log_pos (by exact_mod_cast hn)
  change 7/15 ≤ v at hv
  change v < 1 at hv'
  obtain ⟨r, hr, hD⟩ := D_attained hv'
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have h₁ : 0 < (r:ℝ) - 1 := by linarith
  have h₂ : 0 < (r:ℝ) - 2 := by linarith
  have hd : d = L * D v := congrArg (L * ·) (B_eq_D hv)
  have hd₀ : 0 ≤ d := mul_nonneg hL.le (B_nonneg _)
  obtain ⟨hlo, hhi⟩ := (D_eq_term_iff hr).mp hD
  refine ⟨r, hr, ?_⟩
  intro μ
  have hm : (r:ℝ)*μ = L := mul_div_cancel₀ _ hp.ne'
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [hd, hD, term]
    unfold μ v
    field_simp
    ring
  · by_cases h : r = 3
    · have h₃ : (r:ℝ) = 3 := by exact_mod_cast h
      rw [h₃] at hm ⊢
      have hb : d ≤ L * (1/5) :=
        mul_le_mul_of_nonneg_left ((antitone_B hv).trans_eq B_middle) hL.le
      linarith
    have hu := antitone_D (hlo.resolve_left h)
    rw [D_at_crossing (by omega : 3 ≤ r-1), Nat.cast_sub (by omega),
      Nat.cast_one, sub_add_cancel] at hu
    calc
      _ ≤ ((r:ℝ)-1)*d := mul_le_mul_of_nonneg_right (by linarith) hd₀
      _ ≤ ((r:ℝ)-1)*(L*(1 / (((r:ℝ)-1)*r))) := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL.le) h₁.le
      _ = μ := by unfold μ; field_simp
  · have hu := antitone_D hhi
    rw [D_at_crossing hr] at hu
    calc
      μ = ((r:ℝ)+1)*(L*(1 / ((r:ℝ)*(r+1)))) := by unfold μ; field_simp
      _ ≤ ((r:ℝ)+1)*d := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL.le) (by linarith)

private lemma parameters_size {L J T μ d r : ℝ} (hL : 0 < L) (hj : J = log L)
    (hJ : 1000 ≤ J) (hv : 7/15 * L ≤ T + J) (hr : 3 ≤ r) (hd : J/2 ≤ d)
    (hm : r*μ = L) (he : L - T = μ + J + (r-2)*d)
    (hlo : (r-4/3)*d ≤ μ) (hhi : μ ≤ (r+1)*d) :
    μ + r + 1 ≤ T ∧ log 2 + T + r * log (64*μ) ≤ L ∧ 512 ≤ μ ∧ 2*r ≤ μ := by
  have hd' : 500 ≤ d := by linarith
  have hd₀ : 0 < d := by linarith
  have hμ : (r-4/3)*500 ≤ μ :=
    (mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ r-4/3)).trans hlo
  have hμ₀ : 0 < μ := by linarith
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₆ : log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num, log_pow, Nat.cast_ofNat]
    linarith
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · have h := log_le_sub_one_of_pos (show 0 < L/64 by positivity)
    rw [log_div hL.ne' (by norm_num), ← hj] at h
    linarith [mul_le_mul_of_nonneg_right hr hμ₀.le]
  · have hs : μ^2 ≤ 2*L*d := by
      rw [← hm]
      linarith [mul_le_mul_of_nonneg_right hhi hμ₀.le,
        mul_le_mul_of_nonneg_right (by linarith : 1 ≤ r) (mul_nonneg hd₀.le hμ₀.le)]
    have hlog := log_le_log (by positivity) hs
    rw [log_pow, Nat.cast_ofNat, log_mul (by positivity) hd₀.ne',
      log_mul (by norm_num) hL.ne', ← hj] at hlog
    have hld := log_le_sub_one_of_pos (show 0 < d/16 by positivity)
    rw [log_div hd₀.ne' (by norm_num)] at hld
    have hcost : log (64*μ) ≤ J/2 + d/10 := by
      rw [log_mul (by norm_num) hμ₀.ne']
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
    linarith [mul_le_mul_of_nonneg_left hcost (by linarith : 0 ≤ r),
      mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ r-2),
      mul_le_mul_of_nonneg_right hr hd₀.le]

/-- Uniform parameter bounds for the support construction at and above
the logarithmic cutoff. -/
theorem global_parameters_large {n t : ℕ} (hn : 1 < n) (ht : 1 ≤ t)
    (hv : 7/15 ≤ (log t + log (log n)) / log n)
    (hv' : (log t + log (log n)) / log n < 1)
    (hJ : 1000 ≤ log (log n))
    (hd : log (log n)/2 ≤ log n * B ((log t + log (log n))/log n)) :
    let L := log n
    let J := log L
    let d := L * B ((log t + J)/L)
    ∃ r : ℕ, 3 ≤ r ∧
      let μ := L/r
      (r:ℝ)*μ = L ∧ L - log t = μ + J + ((r:ℝ)-2)*d ∧
      ((r:ℝ)-4/3)*d ≤ μ ∧ μ ≤ ((r:ℝ)+1)*d ∧
      μ + r + 1 ≤ log t ∧ log 2 + log t + r * log (64*μ) ≤ L ∧
      512 ≤ μ ∧ 2*(r:ℝ) ≤ μ := by
  obtain ⟨r, hr, hm, he, hlo, hhi⟩ := global_parameters hn ht hv hv'
  have hL : 0 < log n := log_pos (by exact_mod_cast hn)
  exact ⟨r, hr, hm, he, hlo, hhi, parameters_size hL rfl hJ
    ((le_div_iff₀ hL).mp hv) (by exact_mod_cast hr) hd hm he hlo hhi⟩

theorem eventually_global_parameters :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      7/15 ≤ (log t + log (log n)) / log n →
      (log t + log (log n)) / log n < 1 →
      log (log n)/2 ≤ log n * B ((log t + log (log n))/log n) →
      let L := log n
      let J := log L
      let d := L * B ((log t + J)/L)
      ∃ r : ℕ, 3 ≤ r ∧
        let μ := L/r
        (r:ℝ)*μ = L ∧ L - log t = μ + J + ((r:ℝ)-2)*d ∧
        ((r:ℝ)-4/3)*d ≤ μ ∧ μ ≤ ((r:ℝ)+1)*d ∧
        μ + r + 1 ≤ log t ∧ log 2 + log t + r * log (64*μ) ≤ L ∧
        512 ≤ μ ∧ 2*(r:ℝ) ≤ μ := by
  have hj : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, hj.eventually_ge_atTop 1000] with n hn hJ
  exact fun _ ht hv hv' hd => global_parameters_large hn ht hv hv' hJ hd

end KiwiLean.P16a
