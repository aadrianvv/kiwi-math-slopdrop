import KiwiLean.PermutationCompression.Wave42_6HighDimension
import Mathlib.Analysis.SpecificLimits.Basic

namespace KiwiLean.Wave42_6
open Filter

set_option maxHeartbeats 1500000 in
theorem worstMean_tendsto_one (d p : ℕ → ℕ)
    (hd : ∀ n, 2≤d n) (hp : ∀ n, p n≤d n-1)
    (h : Tendsto (fun n => (p n : ℝ)/Real.sqrt (d n)) atTop atTop) :
    Tendsto (fun n => worstMean (Fin (d n)) (p n)) atTop (nhds 1) := by
  let μ := fun n => (((p n+1 : ℕ):ℝ)^2)/(d n)
  have hμ : Tendsto μ atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [h.eventually (eventually_ge_atTop (max 1 z))] with n hn
    let x := (p n : ℝ)/Real.sqrt (d n)
    have hX : 1≤x := (le_max_left _ _).trans hn
    have HZ : z≤x := (le_max_right _ _).trans hn
    have HM : x^2≤μ n := by
      have hD : 0 ≤ (d n : ℝ) := by positivity
      change ((p n : ℝ)/Real.sqrt (d n))^2≤(((p n+1 : ℕ):ℝ)^2)/(d n)
      rw [div_pow,Real.sq_sqrt hD]
      apply div_le_div_of_nonneg_right _ hD
      have H : (p n : ℝ)≤((p n+1 : ℕ):ℝ) := by exact_mod_cast (Nat.le_succ (p n))
      exact sq_le_sq' (by linarith [show (0:ℝ)≤p n by positivity]) H
    exact HZ.trans ((show x≤x^2 by nlinarith).trans HM)
  have hL : Tendsto (fun n => 1-4/μ n) atTop (nhds 1) := by
    have I : Tendsto (fun n => (μ n)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp hμ
    simpa [div_eq_mul_inv] using (I.const_mul (4:ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [hμ.eventually (eventually_ge_atTop 2)] with n hn
    simpa [μ] using worstMean_high_lower (α:=Fin (d n)) (p:=p n) (by simpa using hd n) (by simpa using hp n) (by simpa [μ] using hn)
  · filter_upwards [] with n
    exact worstMean_le_one (α:=Fin (d n)) (p:=p n) (by simpa using hd n)

#print axioms worstMean_tendsto_one
end KiwiLean.Wave42_6
