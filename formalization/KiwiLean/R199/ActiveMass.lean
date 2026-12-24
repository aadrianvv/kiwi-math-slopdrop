import KiwiLean.R199.PhaseChain

/-!
# Bounded reciprocal mass of the active primes without Halász

The phase can vary with N. The chain comparison handles primes up
to a fixed power of N; the remaining primes have bounded reciprocal
mass by the first moment and the elementary product bound.
-/

namespace KiwiLean.R199

open Finset Filter Real PrimeWindows PhaseRatios
noncomputable section

def activePrimes (f : Phase) (N : ℕ) :=
  (Nat.primesLE N).filter fun p => 1 / (log N)^4 < ‖f.value p - 1‖

private def tail (N J : ℕ) := (Nat.primesLE N).filter fun p : ℕ => (3:ℝ)^J < p

private theorem tail_weight {N J n : ℕ} (_hj : 0 < J) (hn : n ∈ segment N) :
    weight (tail N J) n * (J * log 3) ≤ log N := by
  let S := (tail N J).filter fun p => p ∣ n
  obtain ⟨pos, le⟩ := mem_Icc.mp hn
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨mem, div⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp mem).1,
      div, Nat.one_le_iff_ne_zero.mp pos⟩
  have div := (prod_dvd_prod_of_subset S n.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd n)
  have bound : (∏ p ∈ S, p) ≤ N := (Nat.le_of_dvd pos div).trans le
  have lower : (∏ _p ∈ S, (3:ℝ)^J) ≤ ∏ p ∈ S, (p:ℝ) := by
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.le
  rw [prod_const, ← Nat.cast_prod] at lower
  have lg := log_le_log (by positivity) (lower.trans (Nat.cast_le.mpr bound))
  rw [log_pow, log_pow] at lg
  rw [weight, sum_boole]
  exact lg

private theorem large_prime_mass {N J : ℕ} (hn : 0 < N) (hj : 0 < J) {C : ℝ}
    (scale : log N ≤ C*(J*log 3)) :
    mass (tail N J) ≤ C+1 := by
  have jp : 0 < (J:ℝ)*log 3 := mul_pos (by exact_mod_cast hj) (log_pos (by norm_num))
  have card : ((tail N J).card:ℝ) ≤ N := by
    have sub : tail N J ⊆ segment N := by
      intro p hp
      obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨prime.pos, le⟩
    exact_mod_cast (card_le_card sub).trans_eq (card_segment N)
  have upper : ∑ n ∈ segment N, weight (tail N J) n ≤ N*C := by
    calc
      _ ≤ ∑ _n ∈ segment N, C :=
        sum_le_sum (fun _ h => le_of_mul_le_mul_right ((tail_weight hj h).trans scale) jp)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_segment]
  have low := weight_lower (N:ℝ) (tail N J)
  rw [Nat.floor_natCast] at low
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast hn)
  linarith

private theorem scales {N J K : ℕ} (hn : 0 < N) (hj : 1 ≤ J)
    (logBound : (6+3*(K:ℝ)+K*K)*J*log 3 ≤ log N) :
    500*((3:ℝ)^(K*J))^3*3^(K*(K*J)) ≤ N := by
  have c : (500:ℝ) ≤ 3^(6*J) :=
    (show (500:ℝ) ≤ 3^(6:ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hj))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
    (by positivity)).trans ?_
  apply (log_le_log_iff (by positivity) (by exact_mod_cast hn)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  push_cast
  linarith

private theorem threshold {J : ℕ} {L : ℝ} (big : 1000 ≤ L) (le : J ≤ L) :
    (200*(J:ℝ)+1)*(4*(1/L^6)) ≤ 1/L^4 := by
  have pos : 0 < L := by linarith
  field_simp
  nlinarith

theorem active_mass_at :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (f : Phase) (c : ℂ), ‖c‖ = 1 →
      DenseAt f N c (1/(log N)^6) (18/100) → mass (activePrimes f N) ≤ C := by
  obtain ⟨K, kpos, synced⟩ := exists_synchronized
  let D := 6 + 3*(K:ℝ) + K*K
  have dp : 6 ≤ D := by unfold D; nlinarith [show 0 ≤ (K:ℝ) by positivity]
  have lg : 1/2 < log 3 :=
    (show 1/2 < log 2 by linarith [log_two_gt_d9]).trans_le
      (log_le_log (by norm_num) (by norm_num))
  have lp : 0 < log 3 := by linarith
  have c : 1 ≤ D * log 3 := by nlinarith
  have pos := zero_lt_one.trans_le c
  obtain ⟨M, ok⟩ := eventually_atTop.mp synced
  refine ⟨120000 + (2*D+1), by linarith, ?_⟩
  let J := fun N : ℕ => ⌊log N / (D*log 3)⌋₊
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop 1000),
    (grow.atTop_div_const pos).eventually (eventually_ge_atTop ((max M 1 : ℕ) : ℝ)),
    eventually_gt_atTop 0] with N big large hn
  intro f z unit dense
  have jm : max M 1 ≤ J N := Nat.le_floor large
  have jp := (le_max_right M 1).trans jm
  have jj := (le_max_left M 1).trans jm
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have lower : (J N:ℝ) * (D*log 3) ≤ log N :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (by linarith) pos.le))
  have small : (J N:ℝ) ≤ log N :=
    (le_mul_of_one_le_right (by positivity) c).trans lower
  have rise : log N < ((J N:ℝ)+1) * (D*log 3) :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have tailBound : mass (tail N (J N)) ≤ 2*D+1 := by
    apply large_prime_mass hn jp
    have one : (1:ℝ) ≤ J N := by exact_mod_cast jp
    linarith [mul_le_mul_of_nonneg_right one pos.le]
  have short : 500*((3:ℝ)^(K*J N))^3*3^(K*(K*J N)) ≤ N := by
    apply scales hn jp
    change D * J N * log 3 ≤ log N
    linarith
  obtain ⟨B, bound, good⟩ := short_prime_control_at nn unit dense kpos (ok _ jj)
    (ok _ (jj.trans (Nat.le_mul_of_pos_left _ kpos))) short
  have sub : activePrimes f N ⊆ B ∪ tail N (J N) := by
    intro p hp
    obtain ⟨mem, active⟩ := mem_filter.mp hp
    by_cases large : (3:ℝ)^(J N) < p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,large⟩)
    · apply mem_union_left
      by_contra miss
      exact active.not_ge ((good p (Nat.prime_of_mem_primesLE mem) (le_of_not_gt large) miss).trans
        (threshold big small))
  exact (mass_mono sub).trans ((mass_union_le _ _).trans (add_le_add bound tailBound))

theorem active_mass_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ f : Phase,
      DenseAt f N 1 (1/(log N)^6) (18/100) → mass (activePrimes f N) ≤ C := by
  obtain ⟨C, one, bound⟩ := active_mass_at
  refine ⟨C, one, ?_⟩
  filter_upwards [bound] with N h f
  exact h f 1 norm_one

end
end KiwiLean.R199
