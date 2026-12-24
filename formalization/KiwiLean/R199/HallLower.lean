import KiwiLean.R199.HallIntegral
import KiwiLean.R199.HallPairBound

/-!
# R199: sharp lower bound without the real spectrum theorem

Evaluate the reciprocal-prime pair loss at the Hall–Montgomery cutoff
by the two elementary Mertens estimates and the ordered-pair integral.
All errors tend to zero uniformly. In particular no equality case of
the real spectrum theorem is needed to attain the lower bound.
-/

namespace KiwiLean.R199

open Finset Filter Real Mertens
noncomputable section

namespace Hall

private theorem pair_upper {a B N : ℝ} (ha : 1 < a) (hn : 0 < N)
    (hB : 1 ≤ B) (h : log N / log a = 1+B) :
    (∑ p ∈ primes a (N/a), (p:ℝ)⁻¹ * mass (primes a (N/p))) ≤
      2*H B + 16/log a * log B + 8/log a * mass (primes a N) := by
  have ap := zero_lt_one.trans ha
  have la := log_pos ha
  have hb : log (N/a) / log a = B := by
    rw [log_div hn.ne' ap.ne',sub_div,h,div_self la.ne']
    ring
  have ab : a ≤ N/a := (log_le_log_iff ap (div_pos hn ap)).mp
    ((one_le_div la).mp (hB.trans_eq hb.symm))
  have sub : primes a (N/a) ⊆ primes a N := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := mem_primes.mp hp
    exact mem_primes.mpr ⟨pr,lo,hi.trans (div_le_self hn.le ha.le)⟩
  have term (p : ℕ) (hp : p ∈ primes a (N/a)) :
      (p:ℝ)⁻¹ * mass (primes a (N/p)) ≤
        kernel a B p * (p:ℝ)⁻¹ + 8/log a * (p:ℝ)⁻¹ := by
    obtain ⟨_,lo,hi⟩ := mem_primes.mp hp
    have pp := ap.trans lo
    have ap' : a ≤ N/p := (le_div_iff₀ pp).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ ap).mp hi)
    have est := (abs_le.mp (harmonic ha ap')).2
    rw [log_div hn.ne' pp.ne',sub_div,h] at est
    unfold kernel
    linarith [mul_le_mul_of_nonneg_right est (inv_nonneg.mpr pp.le)]
  apply (sum_le_sum term).trans
  rw [sum_add_distrib,← mul_sum]
  have first := (abs_le.mp (kernel_test ha ab hb)).2
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (mass_mono sub) (by positivity))

private theorem large_primes_range (N : ℕ) :
    largePrimes N = primes (cutoff N) N := by simp [largePrimes,primes]

private theorem large_primes_filter {N : ℕ} {x : ℝ} (h : x ≤ N) :
    (largePrimes N).filter (fun q : ℕ => (q:ℝ) ≤ x) = primes (cutoff N) x := by
  ext p
  rw [large_primes_range,mem_filter,mem_primes,mem_primes]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h' => ⟨⟨h'.1,h'.2.1,h'.2.2.trans h⟩,h'.2.2⟩⟩

private theorem finite_lower {N : ℕ} (hN : 1 < N) (hs : 8 ≤ log (cutoff N)) :
    (alpha-40/log (cutoff N))*N - (Nat.primesLE N).card ≤ (extremizer N).card := by
  let a := cutoff N
  let B := √(exp 1)
  have nn : (1:ℝ) < N := by exact_mod_cast hN
  have np := zero_lt_one.trans nn
  have bp : 0 < B := by unfold B; positivity
  have bu : B ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by linarith [exp_one_lt_three])
  have blog : log B = 1/2 := by rw [show B = _ from rfl,log_sqrt (exp_pos _).le,log_exp]
  have hb : 1 ≤ B := (log_le_log_iff zero_lt_one bp).mp (by rw [log_one,blog]; norm_num)
  have ap : 1 < a := one_lt_rpow nn (by positivity)
  have lp := log_pos ap
  have h : log N / log a = 1+B := by
    have ln := log_pos nn
    change log N / log ((N:ℝ)^((1+B)⁻¹)) = _
    rw [log_rpow np]
    field_simp
  have an := (log_le_log_iff (zero_lt_one.trans ap) np).mp
    ((one_le_div lp).mp (show 1 ≤ log N / log a by rw [h]; linarith))
  have prime := abs_le.mp (harmonic ap an)
  rw [h] at prime
  have m : mass (primes a N) ≤ 3 := by
    have d : 8/log a ≤ 1 := (div_le_one lp).mpr hs
    linarith [log_le_sub_one_of_pos (show 0 < 1+B by positivity)]
  have pair := pair_upper ap np hb h
  rw [blog] at pair
  have pair' : (∑ p ∈ primes a (N/a), (p:ℝ)⁻¹ * mass (primes a (N/p))) ≤
      2*H B + 32/log a := by
    have pm := mul_le_mul_of_nonneg_left m (show 0 ≤ 8/log a by positivity)
    simp only [div_eq_mul_inv] at pair pm ⊢
    norm_num at pair
    linarith
  have ach : alpha = log (1+B) - 2*H B := by
    unfold alpha hallD B H
    ring
  have hl := hall_pair_lower N
  rw [large_primes_filter (div_le_self np.le ap.le)] at hl
  have pair_eq : (∑ p ∈ primes a (N/a), (p:ℝ)⁻¹ *
      mass ((largePrimes N).filter (fun q : ℕ => (q:ℝ) ≤ N/p))) =
      ∑ p ∈ primes a (N/a), (p:ℝ)⁻¹ * mass (primes a (N/p)) := by
    refine sum_congr rfl fun p hp => ?_
    have pr := (mem_primes.mp hp).1
    rw [large_primes_filter (div_le_self np.le (show (1:ℝ) ≤ p by exact_mod_cast pr.one_le))]
  rw [pair_eq,large_primes_range] at hl
  apply le_trans _ hl
  change (alpha-40/log a)*N - _ ≤ N * mass (primes a N) - _ - _
  rw [ach]
  have h₁ := mul_le_mul_of_nonneg_left prime.1 np.le
  have h₂ := mul_le_mul_of_nonneg_left pair' np.le
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

end Hall

theorem hall_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (alpha-ε)*N ≤ ((extremizer N).card : ℝ) := by
  have hx : Tendsto cutoff atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (1 + √(exp 1))⁻¹)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp hx
  filter_upwards [eventually_gt_atTop 1,hl.eventually (eventually_ge_atTop 8),
    hl.eventually (eventually_ge_atTop (40/(ε/2))),eventually_few_primes
    (by positivity : 0 < ε/2)] with N hN h₁ h₂ hπ
  change 8 ≤ log (cutoff N) at h₁
  change 40/(ε/2) ≤ log (cutoff N) at h₂
  have lp : 0 < log (cutoff N) := by linarith
  have he' : 40/log (cutoff N) ≤ ε/2 :=
    (div_le_iff₀ lp).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp h₂)
  apply le_trans _ (Hall.finite_lower hN h₁)
  linarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg N)]

end
end KiwiLean.R199
