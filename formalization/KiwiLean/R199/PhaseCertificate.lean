import KiwiLean.R199.LargePrimeCutoff

/-!
# Uniform approximate phase certificate for equal subset-product parity

For every fixed logarithmic accuracy, a completely multiplicative
phase takes values near -1 on all but an arbitrarily small proportion
of [N] among the members of A. The threshold is uniform over A.
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

def misses (A : Finset ℕ) (f : Phase) (t : ℝ) :=
  A.filter fun n => t < ‖1 + f.value n‖

private theorem misses_le_energy (A : Finset ℕ) (f : Phase) {L : ℝ} (pos : 0 < L) :
    ((misses A f (1/L)).card:ℝ) ≤ (∑ n ∈ A, ‖1 + f.value n‖^2) * L^2 := by
  rw [sum_mul]
  calc
    _ = ∑ _n ∈ misses A f (1/L), (1:ℝ) := by simp
    _ ≤ ∑ n ∈ misses A f (1/L), ‖1 + f.value n‖^2 * L^2 := by
      apply sum_le_sum
      intro n hn
      have gt := (div_lt_iff₀ pos).mp (mem_filter.mp hn).2
      rw [← mul_pow]
      nlinarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private theorem eventually_energy {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      8 * (⌊(N:ℝ)^(1-δ)⌋₊:ℝ) * log ((N:ℝ)*N+1) * (log N ^ k)^2 ≤ ε * N := by
  have slow := (isLittleO_log_rpow_rpow_atTop ((k*2+1:ℕ):ℝ) d).bound
    (show 0 < ε/24 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually slow, eventually_ge_atTop 2] with N h hN
  have big : (2:ℝ) ≤ N := by exact_mod_cast hN
  have pos : 0 < (N:ℝ) := by linarith
  have ln := log_pos (show (1:ℝ) < N by linarith)
  have small : log ((N:ℝ)*N+1) ≤ 3 * log N := by
    have le : (N:ℝ)*N+1 ≤ (N:ℝ)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ (N:ℝ)-2 by linarith) (sq_nonneg (N:ℝ))]
    simpa only [Real.log_pow, Nat.cast_ofNat] using log_le_log (by positivity) le
  have floor := Nat.floor_le (show 0 ≤ (N:ℝ)^(1-δ) by positivity)
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg ln.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg pos.le δ)] at h
  have inv : (N:ℝ)^(1-δ) * (N:ℝ)^δ = N := by
    rw [← Real.rpow_add pos, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ 8 * (N:ℝ)^(1-δ) * (3*log N) * (log N ^ k)^2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left small (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left floor (by norm_num)) (by positivity))
    _ = 24 * (N:ℝ)^(1-δ) * (log N)^(k*2+1) := by rw [pow_succ (log N) (k*2), pow_mul]; ring
    _ ≤ 24 * (N:ℝ)^(1-δ) * (ε/24 * (N:ℝ)^δ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ε*N := by
      calc
        _ = ε * ((N:ℝ)^(1-δ)*(N:ℝ)^δ) := by ring
        _ = _ := by rw [inv]

theorem phase_certificate (k : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ segment N, EqualParity A →
      ∃ f : Phase, ((misses A f (1 / (log N)^k)).card:ℝ) ≤ ε*N := by
  let δ := min (ε/32) (1/2)
  have d : 0 < δ := lt_min (by positivity) (by norm_num)
  have loss : 16*δ ≤ ε/2 := by linarith [show δ ≤ ε/32 from min_le_left _ _]
  filter_upwards [LargePrimeCutoff.eventually_loss d (min_le_right _ _),
    eventually_energy d (show 0 < ε/2 by positivity) k, eventually_gt_atTop 1] with N cut bound big
  intro A sub par
  let Y := ⌊(N:ℝ)^(1-δ)⌋₊
  obtain ⟨f, energy⟩ := PrimeCoordinates.phase_energy sub par Y
  let L := (log N)^k
  have lpos : 0 < L := pow_pos (log_pos (by exact_mod_cast big)) _
  have bad : ((misses (smooth A Y) f (1/L)).card:ℝ) ≤ ε/2*N :=
    (misses_le_energy _ _ lpos).trans
      ((mul_le_mul_of_nonneg_right energy (sq_nonneg L)).trans bound)
  have outside : ((A \ smooth A Y).card:ℝ) ≤ ε/2*N :=
    (cut A sub).trans (mul_le_mul_of_nonneg_right loss (by positivity))
  have union : misses A f (1/L) ⊆ (A \ smooth A Y) ∪ misses (smooth A Y) f (1/L) := by
    intro n hn
    obtain ⟨ha, atn⟩ := mem_filter.mp hn
    by_cases keep : n ∈ smooth A Y
    · exact mem_union_right _ (mem_filter.mpr ⟨keep, atn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, keep⟩)
  have card := (card_le_card union).trans (card_union_le _ _)
  have real : ((misses A f (1/L)).card:ℝ) ≤ (A \ smooth A Y).card +
      ((misses (smooth A Y) f (1/L)).card:ℝ) := by exact_mod_cast card
  exact ⟨f, real.trans (by linarith)⟩

end
end KiwiLean.R199
