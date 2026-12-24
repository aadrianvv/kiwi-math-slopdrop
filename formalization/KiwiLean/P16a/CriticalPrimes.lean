module

public import KiwiLean.P16a.SupportUpper
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Two elementary estimates for the prime reservoir at the critical scale.
Above the square root, distinct primes have disjoint sets of positive
multiples. Iterating this observation bounds the sum of prime reciprocals. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real

private lemma multiple_count (n p : ℕ) :
    #{x ∈ Icc 1 n | p ∣ x} = n / p := by
  rw [← Nat.card_multiples']
  congr 1
  ext x
  simp only [mem_filter,mem_Icc,mem_range]
  omega

private lemma large_multiple_count (n : ℕ) :
    ∑ p ∈ Nat.primesLE n \ Nat.primesLE n.sqrt, n / p ≤ n := by
  let R := Nat.primesLE n \ Nat.primesLE n.sqrt
  let I (p : ℕ) := (Icc 1 n).filter (fun x => p ∣ x)
  have gt (p) (hp : p ∈ R) : n.sqrt < p :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr
      ⟨h,Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1⟩)
  have hf (p) (hp : p ∈ R) (x) (hx : x ∈ I p) : p ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1,
      (mem_filter.mp hx).2,ne_of_gt (mem_Icc.mp (mem_filter.mp hx).1).1⟩
  have hd : (R : Set ℕ).PairwiseDisjoint I := by
    intro p hp q hq hne
    refine disjoint_left.mpr fun x hx hx' => hne ?_
    exact unique_large_factor (mem_Icc.mp (mem_filter.mp hx).1).2
      (hf p hp x hx) (hf q hq x hx') (gt p hp) (gt q hq)
  have hsub : R.biUnion I ⊆ Icc 1 n := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hc := card_le_card hsub
  rw [card_biUnion hd] at hc
  simpa only [I,multiple_count,Nat.card_Icc,Nat.add_sub_cancel] using hc

private lemma large_prime_sum {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Nat.primesLE n \ Nat.primesLE n.sqrt, (p:ℝ)⁻¹ ≤ 2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n \ Nat.primesLE n.sqrt, 2 * ((n / p : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
      have h := Nat.div_pos hle hp.pos
      have hh := Nat.lt_div_mul_add (a := n) hp.pos
      have hm : p ≤ n / p * p := Nat.le_mul_of_pos_left p h
      exact_mod_cast (show n ≤ 2 * (n/p) * p by rw [mul_assoc]; omega)
    _ ≤ _ := by
      rw [← mul_sum,← Nat.cast_sum,mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (large_multiple_count n)) (by norm_num)

private lemma elementary_prime_sum (n : ℕ) (hn : 4 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ 16 + 4 * log (log n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    by_cases h : 16 ≤ n
    · have hroot : 4 ≤ n.sqrt := Nat.le_sqrt.mpr h
      have hi := ih n.sqrt (Nat.sqrt_lt_self (by omega)) hroot
      have hr : (4:ℝ) ≤ n.sqrt := by exact_mod_cast hroot
      have hr' : 0 < log n.sqrt := log_pos (by linarith)
      have hs : (n.sqrt:ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast Nat.sqrt_le n
      have hh := log_le_log (by positivity) hs
      rw [log_pow, Nat.cast_ofNat] at hh
      have hlog := log_le_log (by positivity) hh
      rw [log_mul (by positivity) hr'.ne'] at hlog
      rw [← sum_sdiff (Nat.primesLE_mono (Nat.sqrt_le_self n))]
      linarith only [hi,hlog,log_two_gt_d9,large_prime_sum (by omega : 0 < n)]
    · have hlog := log_le_log (by norm_num) hn'
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hlog
      have hlog' := log_nonneg (show 1 ≤ log n by linarith [log_two_gt_d9])
      have hcard : (Nat.primesLE n).card ≤ n := by
        have hsub : Nat.primesLE n ⊆ Icc 1 n := fun p hp =>
          mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.le_of_mem_primesLE hp⟩
        simpa using card_le_card hsub
      have hc : ((Nat.primesLE n).card:ℝ) ≤ 16 := by exact_mod_cast (by omega : (Nat.primesLE n).card ≤ 16)
      refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun p hp => ?_)) ?_
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      · rw [sum_const,nsmul_eq_mul]
        linarith

theorem eventually_prime_inverse_sum :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ 10 * log (log n) := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 4,ht.eventually_ge_atTop 3] with n hn hj
  change 3 ≤ log (log n) at hj
  linarith only [elementary_prime_sum n hn,hj]

private lemma divisors_lower {x : ℕ} (hx : x ≠ 0) :
    (2:ℝ)^x.primeFactors.card ≤ x.divisors.card := by
  suffices 2^x.primeFactors.card ≤ x.divisors.card by exact_mod_cast this
  rw [Nat.card_divisors hx, ← prod_const]
  refine prod_le_prod fun p hp => ?_
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  have := hp'.factorization_pos_of_dvd hx hd
  omega

private lemma harmonic_interval (n : ℕ) :
    ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹ ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < (n:ℝ) := by positivity
    have hu := one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div (by positivity) hn'.ne', inv_div] at hu
    have he : ((n:ℝ)+1)⁻¹ = 1 - n / ((n:ℝ)+1) := by field_simp; ring
    linarith only [hu,ih,he]

private lemma divisor_sum (n : ℕ) :
    ∑ x ∈ Icc 1 n, (x.divisors.card : ℝ) ≤ n * (1 + log n) := by
  have he (x : ℕ) (hx : x ∈ Icc 1 n) :
      (x.divisors.card:ℝ) = ∑ d ∈ Icc 1 n, if d ∣ x then (1:ℝ) else 0 := by
    rw [sum_boole]
    have hd : x.divisors = (Icc 1 n).filter (fun d => d ∣ x) := by
      ext d
      exact ⟨fun h => mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors h,(Nat.divisor_le h).trans (mem_Icc.mp hx).2⟩,
        Nat.dvd_of_mem_divisors h⟩,fun h => Nat.mem_divisors.mpr
        ⟨(mem_filter.mp h).2,ne_of_gt (mem_Icc.mp hx).1⟩⟩
    rw [hd]
  rw [sum_congr rfl he,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_interval n) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_boole,multiple_count,← div_eq_mul_inv]
  exact Nat.cast_div_le

/-- A uniform tail bound for the number of distinct prime factors. -/
theorem eventually_large_support :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      (#{x ∈ Icc 1 n | 4 * (log ((n:ℝ)/t) + log (log n)) < (x.primeFactors.card:ℝ)} : ℝ)
        ≤ (t:ℝ)/4 := by
  have htend := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [htend.eventually_ge_atTop 8] with n hl t ht htn
  change 8 ≤ log n at hl
  have hl' : 0 < log n := by linarith
  have ht' : 0 < (t:ℝ) := by positivity
  have hr : 1 ≤ (n:ℝ)/t := (one_le_div ht').mpr (Nat.cast_le.mpr htn)
  let r := (n:ℝ)/t * log n
  let S := (Icc 1 n).filter fun x =>
    4 * (log ((n:ℝ)/t) + log (log n)) < (x.primeFactors.card:ℝ)
  have hr' : 8 ≤ r := by unfold r; nlinarith
  have hc (x : ℕ) (hx : x ∈ S) : 8*r ≤ (x.divisors.card:ℝ) := by
    have hy := (mem_filter.mp hx).2
    have hx' : 0 ≤ (x.primeFactors.card:ℝ) := by positivity
    have hl₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
    have hp : 2 * (log ((n:ℝ)/t) + log (log n)) ≤ (x.primeFactors.card:ℝ) * log 2 :=
      le_trans (by linarith only [hy]) (mul_le_mul_of_nonneg_left hl₂ hx')
    have he := exp_le_exp.mpr hp
    rw [two_mul,exp_add,exp_add,exp_log (by linarith : 0 < (n:ℝ)/t),exp_log hl',
      exp_nat_mul,exp_log (by norm_num)] at he
    exact (mul_le_mul_of_nonneg_right hr' (by linarith : 0 ≤ r)).trans
      (he.trans (divisors_lower (ne_of_gt (mem_Icc.mp (mem_filter.mp hx).1).1)))
  apply le_of_mul_le_mul_right _ (show 0 < 8*r by linarith)
  change (S.card:ℝ) * (8*r) ≤ _
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum hc).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)).trans ((divisor_sum n).trans ?_))
  calc
    _ ≤ (n:ℝ) * (2 * log n) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    _ = _ := by unfold r; field_simp; ring

end KiwiLean.P16a
