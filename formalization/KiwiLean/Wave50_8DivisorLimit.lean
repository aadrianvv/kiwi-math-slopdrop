module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # The divisor estimate and uniform limiting step for Wave 50.8

The divisor count is bounded from its prime factorization. The limiting step
takes the exact Möbius identity and a uniform bound on the normalized descent
counts in its summands as explicit premises.
-/
@[expose] public section

namespace KiwiLean.Wave50_8DivisorLimit

open Finset Filter
open scoped Topology

private lemma succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    omega

/-- A constant suffices for the contribution of a prime below (2^k). -/
private lemma exponent_bound (a : ℕ) {k : ℕ} (hk : 0 < k) :
    (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  have hpart : a + 1 ≤ k * (a / k + 1) := by
    have hmod := Nat.mod_lt a hk
    have hsplit := Nat.div_add_mod a k
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    (a + 1) ^ k ≤ (k * (a / k + 1)) ^ k := Nat.pow_le_pow_left hpart k
    _ ≤ (k * 2 ^ (a / k)) ^ k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left k (succ_le_two_pow (a / k))) k
    _ = k ^ k * 2 ^ (k * (a / k)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (a / k)]
    _ ≤ k ^ k * 2 ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a k))

/-- An explicit elementary divisor estimate, in integral powers. -/
theorem card_divisors_pow_le (n : ℕ) {k : ℕ} (hk : 0 < k) :
    n.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * n := by
  by_cases hn : n = 0
  · simp [hn, hk.ne']
  let weight (p : ℕ) : ℕ := if p < 2 ^ k then k ^ k else 1
  have hw : (∏ p ∈ n.primeFactors, weight p) ≤ (k ^ k) ^ (2 ^ k) := by
    rw [show (∏ p ∈ n.primeFactors, weight p) =
        ∏ _p ∈ n.primeFactors.filter (· < 2 ^ k), k ^ k by
          simpa only [weight] using (Finset.prod_filter (· < 2 ^ k) (fun _ => k ^ k)).symm]
    rw [Finset.prod_const]
    have hcard := Finset.card_le_card (show n.primeFactors.filter (· < 2 ^ k) ⊆
        Finset.range (2 ^ k) from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    rw [Finset.card_range] at hcard
    exact Nat.pow_le_pow_right (Nat.pow_pos hk) hcard
  calc
    n.divisors.card ^ k =
        ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, weight p * p ^ n.factorization p := by
      apply Finset.prod_le_prod
      intro p hp
      by_cases hs : p < 2 ^ k
      · rw [show weight p = k ^ k from ite_eq_left hs]
        exact (exponent_bound _ hk).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
      · rw [show weight p = 1 from ite_eq_right hs, one_mul]
        calc
          (n.factorization p + 1) ^ k ≤ (2 ^ n.factorization p) ^ k :=
            Nat.pow_le_pow_left (succ_le_two_pow _) _
          _ = (2 ^ k) ^ n.factorization p := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm (n.factorization p)]
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (Nat.le_of_not_gt hs) _
    _ = (∏ p ∈ n.primeFactors, weight p) * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ (k ^ k) ^ (2 ^ k) * n := Nat.mul_le_mul_right _ hw

/-- For every positive `k`, the divisor count is bounded by a constant times
`n ^ (1 / k)`. -/
theorem card_divisors_le_rpow (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (n.divisors.card : ℝ) ≤
      (((k ^ k) ^ (2 ^ k) : ℕ) : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ)) := by
  let C : ℝ := (((k ^ k) ^ (2 ^ k) : ℕ) : ℝ)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hpow : (n.divisors.card : ℝ) ^ k ≤ C * (n : ℝ) := by
    dsimp [C]
    exact_mod_cast card_divisors_pow_le n hk
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [Real.mul_rpow hC hnR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hroot
  have heq : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
  simpa only [heq, Real.rpow_one] using hroot

/-- Multiplying the divisor count by any fixed negative power of `n` tends
to zero. -/
theorem tendsto_card_divisors_mul_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n.divisors.card : ℝ) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkR : 0 < (k : ℝ) := (by positivity : 0 < 1 / δ).trans hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have he : 0 < δ - 1 / (k : ℝ) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hkR]
    exact (div_lt_iff₀ hδ).mp hk |>.trans_eq (mul_comm (k : ℝ) δ)
  let C : ℝ := (((k ^ k) ^ (2 ^ k) : ℕ) : ℝ) ^ (1 / (k : ℝ))
  have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(δ - 1 / (k : ℝ)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop he).comp htop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    (n.divisors.card : ℝ) * (n : ℝ) ^ (-δ) ≤
        (C * (n : ℝ) ^ (1 / (k : ℝ))) * (n : ℝ) ^ (-δ) :=
      mul_le_mul_of_nonneg_right (card_divisors_le_rpow n hkN) (by positivity)
    _ = C * (n : ℝ) ^ (-(δ - 1 / (k : ℝ))) := by
      rw [mul_assoc, ← Real.rpow_add hnR]
      congr 2
      ring

/-- The one-based nonempty proper descent sets at size `n`. -/
def nontrivialCuts (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 1 n).powerset.filter fun I => I.Nonempty ∧ I ≠ Finset.Ico 1 n

theorem mem_nontrivialCuts_iff {n : ℕ} {I : Finset ℕ} :
    I ∈ nontrivialCuts n ↔ I ⊆ Finset.Ico 1 n ∧ I.Nonempty ∧ I ≠ Finset.Ico 1 n := by
  simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_powerset]

theorem nontrivialCuts_nonempty {n : ℕ} (hn : 3 ≤ n) : (nontrivialCuts n).Nonempty := by
  refine ⟨{1}, mem_nontrivialCuts_iff.mpr ⟨?_, by simp, ?_⟩⟩
  · intro j hj
    have hjone : j = 1 := Finset.mem_singleton.mp hj
    rw [hjone, Finset.mem_Ico]
    omega
  · intro he
    have htwo : 2 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
    rw [← he] at htwo
    simp at htwo

/-- The cuts divisible by `d`, divided by `d`. -/
def scaledCuts (d : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (I.filter (d ∣ ·)).image (· / d)

theorem mem_scaledCuts_iff {d j : ℕ} {I : Finset ℕ} (hd : d ≠ 0) :
    j ∈ scaledCuts d I ↔ d * j ∈ I := by
  constructor
  · intro h
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp h
    obtain ⟨hiI, hdiv⟩ := Finset.mem_filter.mp hi
    rw [← hij, Nat.mul_div_cancel' hdiv]
    exact hiI
  · intro h
    exact Finset.mem_image.mpr ⟨d * j,
      Finset.mem_filter.mpr ⟨h, dvd_mul_right d j⟩, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hd)⟩

/-- Scaling valid cuts is equivalent to sampling at the internal grid points
of the smaller size. -/
theorem scaledCuts_eq_filter {n d : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Ico 1 n) (hd : d ≠ 0) (hdvd : d ∣ n) :
    scaledCuts d I = (Finset.Ico 1 (n / d)).filter (fun j => d * j ∈ I) := by
  ext j
  rw [mem_scaledCuts_iff hd, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun hj => ⟨?_, hj⟩, And.right⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hI hj)
  constructor
  · by_contra! h
    have hjzero : j = 0 := by omega
    simp [hjzero] at hlo
  · rw [← Nat.mul_div_cancel' hdvd] at hhi
    exact lt_of_not_ge (fun h => hhi.not_ge (Nat.mul_le_mul_left d h))

/-- The divisors other than one, including `n` itself when `n > 1`. -/
def nonidentityDivisors (n : ℕ) : Finset ℕ := n.divisors.filter (1 < ·)

theorem mem_nonidentityDivisors_iff {n d : ℕ} :
    d ∈ nonidentityDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ 1 < d := by
  simp only [nonidentityDivisors, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- The pointwise relative error, with the usual real-number division. -/
noncomputable def relativeError (β βCycle : ℕ → Finset ℕ → ℕ) (n : ℕ) (I : Finset ℕ) : ℝ :=
  |(n : ℝ) * (βCycle n I : ℝ) / (β n I : ℝ) - 1|

/-- Maximum relative error over the actual one-based nontrivial cut sets.
At the sizes where there are no such sets, use zero. -/
noncomputable def maximumError (β βCycle : ℕ → Finset ℕ → ℕ) (n : ℕ) : ℝ :=
  if h : (nontrivialCuts n).Nonempty then (nontrivialCuts n).sup' h (relativeError β βCycle n)
  else 0

private theorem maximumError_nonneg (β βCycle : ℕ → Finset ℕ → ℕ) (n : ℕ) :
    0 ≤ maximumError β βCycle n := by
  unfold maximumError
  split
  · rename_i hs
    obtain ⟨I, hI⟩ := hs
    exact (abs_nonneg _).trans (Finset.le_sup' (relativeError β βCycle n) hI)
  · exact le_rfl

private theorem maximumError_le (β βCycle : ℕ → Finset ℕ → ℕ) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ I ∈ nontrivialCuts n, relativeError β βCycle n I ≤ b) :
    maximumError β βCycle n ≤ b := by
  unfold maximumError
  split
  · exact Finset.sup'_le _ _ h
  · exact hb

open scoped ArithmeticFunction.Moebius

/-- Signed Möbius correction term for a single divisor. -/
noncomputable def correction (β : ℕ → Finset ℕ → ℕ) (n : ℕ) (I : Finset ℕ) (d : ℕ) : ℝ :=
  (μ d : ℝ) * (-1 : ℝ) ^ (I.card - (scaledCuts d I).card) * (β (n / d) (scaledCuts d I) : ℝ)

private theorem abs_correction_le (β : ℕ → Finset ℕ → ℕ) (n : ℕ) (I : Finset ℕ) (d : ℕ) :
    |correction β n I d| ≤ (β (n / d) (scaledCuts d I) : ℝ) := by
  have hμ : |(μ d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  unfold correction
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (Nat.cast_nonneg (β (n / d) (scaledCuts d I)) :
      (0 : ℝ) ≤ (β (n / d) (scaledCuts d I) : ℝ))]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hμ

/-- A signed Möbius identity and a bound on each smaller count imply a pointwise bound. -/
theorem relativeError_le_of_identity (β βCycle : ℕ → Finset ℕ → ℕ) (n : ℕ) (I : Finset ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hβ : 0 < β n I)
    (hid : (n : ℝ) * (βCycle n I : ℝ) - (β n I : ℝ) =
      ∑ d ∈ nonidentityDivisors n, correction β n I d)
    (hcomparison : ∀ d ∈ nonidentityDivisors n, (β (n / d) (scaledCuts d I) : ℝ) ≤ b * (β n I : ℝ)) :
    relativeError β βCycle n I ≤ (n.divisors.card : ℝ) * b := by
  have hβR : 0 < (β n I : ℝ) := by exact_mod_cast hβ
  have hcard : (nonidentityDivisors n).card ≤ n.divisors.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hcardR : ((nonidentityDivisors n).card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast hcard
  have herror : (n : ℝ) * (βCycle n I : ℝ) / (β n I : ℝ) - 1 =
      ((n : ℝ) * (βCycle n I : ℝ) - (β n I : ℝ)) / (β n I : ℝ) := by
    rw [sub_div, div_self hβR.ne']
  unfold relativeError
  rw [herror, hid, abs_div, abs_of_pos hβR]
  apply (div_le_iff₀ hβR).mpr
  calc
    |∑ d ∈ nonidentityDivisors n, correction β n I d| ≤
        ∑ d ∈ nonidentityDivisors n, |correction β n I d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (nonidentityDivisors n).card • (b * (β n I : ℝ)) :=
      Finset.sum_le_card_nsmul _ _ _ (fun d hd => (abs_correction_le β n I d).trans (hcomparison d hd))
    _ ≤ (n.divisors.card : ℝ) * b * (β n I : ℝ) := by
      rw [nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcardR (mul_nonneg hb hβR.le)

/-- The finite Möbius identity and uniform decay with any positive power suffice
for the original uniform convergence statement. Both finite premises concern
the specified counts at the indicated sizes. -/
theorem tendsto_maximumError_of_identity (β βCycle : ℕ → Finset ℕ → ℕ)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hfinite : ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n,
      0 < β n I ∧
      ((n : ℝ) * (βCycle n I : ℝ) - (β n I : ℝ) =
        ∑ d ∈ nonidentityDivisors n, correction β n I d) ∧
      (∀ d ∈ nonidentityDivisors n,
        (β (n / d) (scaledCuts d I) : ℝ) ≤ (C * (n : ℝ) ^ (-δ)) * (β n I : ℝ))) :
    Tendsto (maximumError β βCycle) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C * ((n.divisors.card : ℝ) * (n : ℝ) ^ (-δ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_card_divisors_mul_rpow_neg hδ).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (maximumError_nonneg β βCycle)) ?_
  filter_upwards [hfinite] with n hn
  apply maximumError_le β βCycle n (by positivity)
  intro I hI
  obtain ⟨hβ, hid, hcomparison⟩ := hn I hI
  simpa only [mul_left_comm C (n.divisors.card : ℝ)] using
    relativeError_le_of_identity β βCycle n I (by positivity) hβ hid hcomparison

#print axioms relativeError_le_of_identity
#print axioms tendsto_maximumError_of_identity
#print axioms card_divisors_pow_le
#print axioms tendsto_card_divisors_mul_rpow_neg

end KiwiLean.Wave50_8DivisorLimit
