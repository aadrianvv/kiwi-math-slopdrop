module

public import KiwiLean.P16a.QuantileDiscardBasic

/-! Discarding integers with too many distinct small prime factors. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real
open scoped Classical

private lemma multiples_card_real (n d : ℕ) :
    (#{x ∈ Icc 1 n | d ∣ x}:ℝ) ≤ n * (d:ℝ)⁻¹ := by
  have he : (Icc 1 n).filter (fun x => d ∣ x) =
      (range n.succ).filter (fun x => x ≠ 0 ∧ d ∣ x) := by
    ext x
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  rw [he,Nat.card_multiples',← div_eq_mul_inv]
  exact Nat.cast_div_le

/-- An exponential moment bound from the squarefree divisor expansion. -/
theorem prime_factor_moment (n : ℕ) (P : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ x ∈ Icc 1 n, (1+z)^(x.primeFactors ∩ P).card ≤
      n * exp (z * ∑ p ∈ P, (p:ℝ)⁻¹) := by
  let d (S : Finset ℕ) := ∏ p ∈ S, p
  have hterm (x : ℕ) : (1+z)^(x.primeFactors ∩ P).card ≤
      ∑ S ∈ P.powerset, if d S ∣ x then z ^ S.card else 0 := by
    rw [← prod_const, prod_one_add]
    refine le_trans (sum_le_sum (g := fun S => if d S ∣ x then z ^ S.card else 0) ?_)
      (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr inter_subset_right)
        (fun _ _ _ => by split <;> positivity))
    intro S hS
    have hs := (mem_powerset.mp hS).trans inter_subset_left
    have hd : d S ∣ x :=
      (prod_dvd_prod_of_subset _ _ id hs).trans x.prod_primeFactors_dvd
    rw [prod_const,ite_eq_left hd]
  refine (sum_le_sum (fun x _ => hterm x)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ n * ∏ p ∈ P, (1+z * (p:ℝ)⁻¹) := by
      rw [prod_one_add,mul_sum]
      refine sum_le_sum fun S _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,prod_mul_distrib,prod_const,prod_inv_distrib]
      refine (mul_le_mul_of_nonneg_right (multiples_card_real n (d S))
        (by positivity : 0 ≤ z^S.card)).trans_eq ?_
      unfold d
      rw [Nat.cast_prod]
      ring
    _ ≤ _ := by
      rw [mul_sum,exp_sum]
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity) ?_)
        (Nat.cast_nonneg _)
      intro p _
      rw [add_comm]
      exact add_one_le_exp _

private lemma small_prime_sum {z : ℝ} (hz : 0 < z) :
    ∀ᶠ J : ℝ in atTop, z * (∑ p ∈ Nat.primesLE ⌊exp (J^6)⌋₊, (p:ℝ)⁻¹) ≤ J := by
  have ht := tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 6 ≠ 0)))
  have hsmall := isLittleO_log_id_atTop.bound (show 0 < 1 / (60*z) by positivity)
  filter_upwards [ht.eventually eventually_prime_inverse_sum, ht.eventually_gt_atTop 1,
    eventually_gt_atTop 1,hsmall] with J hsum hk hj hlog
  let k := ⌊exp (J^6)⌋₊
  change 1 < k at hk
  change ∑ p ∈ Nat.primesLE k, (p:ℝ)⁻¹ ≤ 10 * log (log k) at hsum
  change ‖log J‖ ≤ 1 / (60*z) * ‖J‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (log_pos hj),
    abs_of_pos (zero_lt_one.trans hj),div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at hlog
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have h₁ := log_le_log (zero_lt_one.trans hk') (Nat.floor_le (exp_pos (J^6)).le)
  rw [log_exp] at h₁
  have h₂ := log_le_log (log_pos hk') h₁
  rw [log_pow,Nat.cast_ofNat] at h₂
  exact (mul_le_mul_of_nonneg_left hsum hz.le).trans (by
    linarith only [hlog,mul_le_mul_of_nonneg_left h₂ hz.le])

/-- For each fixed D the small-prime condition fails on at most
n divided by ten times the D-th power of the logarithm. -/
theorem eventually_good {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, (#{x ∈ Icc 1 n | ¬good n x} : ℝ) ≤ n / (10 * (log n)^D) := by
  let z := exp (100*(D+2))
  have hz : 0 < z := exp_pos _
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually_ge_atTop 10,(tendsto_log_atTop.comp hl).eventually
    (small_prime_sum hz)] with n hL hsum
  let J := log (log n)
  let P := Nat.primesLE ⌊exp (J^6)⌋₊
  let S := (Icc 1 n).filter (fun x => ¬ good n x)
  change 10 ≤ log n at hL
  have hL' : 0 < log n := by linarith
  change z * (∑ p ∈ P, (p:ℝ)⁻¹) ≤ J at hsum
  have he (x : ℕ) : x.primeFactors ∩ P =
      x.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ exp (J^6)) := by
    ext p
    simp only [mem_inter,mem_filter,P,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Nat.prime_of_mem_primeFactors h.1⟩⟩
  have hterm (x : ℕ) (hx : x ∈ S) :
      exp ((D+2)*J) ≤ (1+z)^(x.primeFactors ∩ P).card := by
    have hc : J/100 ≤ ((x.primeFactors ∩ P).card:ℝ) := by
      rw [he]
      exact not_lt.mp (mem_filter.mp hx).2
    refine le_trans ?_ (pow_le_pow_left₀ hz.le (le_add_of_nonneg_left zero_le_one) _)
    unfold z
    rw [← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ D+2)]
  have hs : (S.card:ℝ) * exp ((D+2)*J) ≤ n * exp J := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum hterm).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans ((prime_factor_moment n P hz.le).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsum) (Nat.cast_nonneg _))))
  change (S.card:ℝ) ≤ _
  rw [le_div_iff₀ (by positivity),rpow_def_of_pos hL']
  apply le_of_mul_le_mul_right _ (exp_pos J)
  refine le_trans ?_ hs
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he' : 10 ≤ exp J := by unfold J; rwa [exp_log hL']
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (exp_pos _).le) (exp_pos J).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  unfold J
  congr 1
  ring

end KiwiLean.P16a
