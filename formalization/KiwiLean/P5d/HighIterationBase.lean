import Mathlib

/-! Extract a rate upper bound from a single moment recursion on
the geometric progression A, AD, AD², ... . -/
namespace KiwiLean.P5d.High
open Filter Real
open scoped Topology
noncomputable section

theorem rate_of_recursion {F W : ℕ → ℝ} {p A B D : ℕ} {γ : ℝ}
    (hp : 0 < p) (hD : 1 < D) (hB : B = A*D) (hA : 0 < A)
    (hF : ∀ n : ℕ, 0 < n → 1 ≤ F n) (hW : ∀ n, (F n)^p ≤ W n)
    (hl : Tendsto (fun n : ℕ ↦ log (F n) / log n) atTop (𝓝 γ))
    (hr : ∀ M : ℕ, 0 < M → W (B*M) ≤ 3*(B:ℝ)*W (A*M)) :
    γ ≤ logb 2 (3*(B:ℝ)) / ((p:ℝ)*logb 2 D) := by
  have hd : 0 < D := by omega
  have hb : 0 < B := by rw [hB]; positivity
  have h₁ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have h₂ : 0 < log (D:ℝ) := log_pos (by exact_mod_cast hD)
  have h₃ : 0 < log 2 := log_pos (by norm_num)
  have h₄ : 0 < W A := (zero_lt_one.trans_le (one_le_pow₀ (hF _ hA))).trans_le (hW A)
  have hi (n : ℕ) : W (A*D^n) ≤ (3*(B:ℝ))^n * W A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← mul_assoc,hB.symm,pow_succ',mul_assoc (3*(B:ℝ))]
      exact (hr _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have hs : Tendsto (fun n : ℕ ↦ A*D^n) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_left _ hA)
      (tendsto_pow_atTop_atTop_of_one_lt hD)
  have hz : Tendsto (fun n : ℕ ↦ log (W A) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ (log (3*(B:ℝ)) + log (W A) / n) / (p*log D))
      atTop (𝓝 (log (3*(B:ℝ)) / (p*log D))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := log (3*(B:ℝ)))).add hz).div_const ((p:ℝ)*log D)
  rw [show logb 2 (3*(B:ℝ)) / ((p:ℝ)*logb 2 D) = log (3*(B:ℝ)) / (p*log D) by
    unfold logb
    field_simp]
  refine le_of_tendsto_of_tendsto (hl.comp hs) hc ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hf := hF (A*D^n) (by positivity)
  have hh := log_le_log (pow_pos (zero_lt_one.trans_le hf) p) ((hW _).trans (hi n))
  rw [log_pow,log_mul (by positivity) h₄.ne',log_pow] at hh
  have hm := div_le_div_of_nonneg_right hh hn'.le
  rw [add_div,mul_comm (n:ℝ),mul_div_cancel_right₀ _ hn'.ne'] at hm
  have hu : (n:ℝ)*log D ≤ log ((A*D^n:ℕ):ℝ) := by
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow]
    exact le_add_of_nonneg_left (log_nonneg (by exact_mod_cast hA))
  change log (F (A*D^n)) / log ((A*D^n:ℕ):ℝ) ≤ _
  calc
    _ ≤ log (F (A*D^n)) / (n*log D) :=
      div_le_div_of_nonneg_left (log_nonneg hf) (by positivity) hu
    _ = ((p:ℝ) * log (F (A*D^n)) / n) / (p*log D) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)

#print axioms rate_of_recursion
end
end KiwiLean.P5d.High
