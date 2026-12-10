module

public import KiwiLean.Wave50_8DivisorLimit
public import KiwiLean.Wave50_8Words
public import Mathlib.Data.Nat.Sqrt

/-! # Uniform convergence for exact descent counts, conditional on the finite comparison

The only premises are the signed divisor identity and uniform power decay for its smaller
descent counts. The positivity of every exact descent count is proved from the permutation
definition.
-/

@[expose] public section

open Filter
open scoped Topology ArithmeticFunction.Moebius

namespace KiwiLean.Wave50_8

open Wave50_8DivisorLimit

/-- Elizalde–Troyka's Conjecture 5.1, over the exact permutation counts. -/
def UniformCycleFraction : Prop := Tendsto (maximumError beta betaCycle) atTop (𝓝 0)

/-- Exact signed Möbius formula after removing its term at divisor one. -/
def SignedDivisorIdentity : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n,
    (n : ℝ) * (betaCycle n I : ℝ) - (beta n I : ℝ) =
      ∑ d ∈ nonidentityDivisors n, correction beta n I d

/-- The standard integer Möbius identity, summed over all divisors, implies the
signed real formula by isolating the divisor one. -/
theorem signedDivisorIdentity_of_full_int
    (h : ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n,
      (n : ℤ) * (betaCycle n I : ℤ) = ∑ d ∈ n.divisors,
        μ d * (-1 : ℤ) ^ (I.card - (scaledCuts d I).card) * (beta (n / d) (scaledCuts d I) : ℤ)) :
    SignedDivisorIdentity := by
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hp
  intro I hI
  have hne : n ≠ 0 := by omega
  have hdivisors : n.divisors.erase 1 = nonidentityDivisors n := by
    ext d
    rw [Finset.mem_erase, nonidentityDivisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hmem⟩
      have hpos := Nat.pos_of_mem_divisors hmem
      exact ⟨hmem, by omega⟩
    · rintro ⟨hmem, hd⟩
      exact ⟨by omega, hmem⟩
  let term (d : ℕ) : ℤ :=
    μ d * (-1 : ℤ) ^ (I.card - (scaledCuts d I).card) * (beta (n / d) (scaledCuts d I) : ℤ)
  have hscaled : scaledCuts 1 I = I := by
    ext j
    rw [mem_scaledCuts_iff (by decide), one_mul]
  have hterm : term 1 = (beta n I : ℤ) := by
    simp [term, hscaled, ArithmeticFunction.isMultiplicative_moebius.map_one]
  have hsum := Finset.sum_erase_add n.divisors term (Nat.one_mem_divisors.mpr hne)
  rw [hdivisors, hterm] at hsum
  have hint : (n : ℤ) * (betaCycle n I : ℤ) - (beta n I : ℤ) =
      ∑ d ∈ nonidentityDivisors n, term d := by
    rw [sub_eq_iff_eq_add, hsum]
    exact hn I hI
  have hcast := congrArg (fun a : ℤ => (a : ℝ)) hint
  simpa [term, correction] using hcast

/-- Any uniform, positive-power decay for the smaller descent counts implies
the original uniform convergence, given the signed divisor identity. -/
theorem uniformCycleFraction_of_comparison (hidentity : SignedDivisorIdentity)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcomparison : ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n, ∀ d ∈ nonidentityDivisors n,
      (beta (n / d) (scaledCuts d I) : ℝ) ≤ (C * (n : ℝ) ^ (-δ)) * (beta n I : ℝ)) :
    UniformCycleFraction := by
  unfold UniformCycleFraction
  apply tendsto_maximumError_of_identity beta betaCycle hC hδ
  filter_upwards [hidentity, hcomparison] with n hn hc
  exact fun I hI => ⟨beta_pos n I, hn I hI, hc I hI⟩

/-- An integral squared comparison discharges the real-power hypothesis at exponent one half. -/
theorem uniformCycleFraction_of_square_comparison (hidentity : SignedDivisorIdentity)
    {C : ℕ}
    (hcomparison : ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n, ∀ d ∈ nonidentityDivisors n,
      n * beta (n / d) (scaledCuts d I) ^ 2 ≤ C ^ 2 * beta n I ^ 2) :
    UniformCycleFraction := by
  apply uniformCycleFraction_of_comparison hidentity (C := (C : ℝ)) (δ := 1 / 2)
    (by positivity) (by norm_num)
  filter_upwards [hcomparison, eventually_ge_atTop (1 : ℕ)] with n hn hnp
  intro I hI d hd
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnp
  have hsq : (n : ℝ) * (beta (n / d) (scaledCuts d I) : ℝ) ^ 2 ≤
      (C : ℝ) ^ 2 * (beta n I : ℝ) ^ 2 := by
    exact_mod_cast hn I hI d hd
  have hsqrt : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hprod : √(n : ℝ) * (beta (n / d) (scaledCuts d I) : ℝ) ≤ (C : ℝ) * (beta n I : ℝ) := by
    rw [← sq_le_sq₀ (by positivity : 0 ≤ √(n : ℝ) * (beta (n / d) (scaledCuts d I) : ℝ))
      (by positivity : 0 ≤ (C : ℝ) * (beta n I : ℝ)), mul_pow, mul_pow, Real.sq_sqrt hnR.le]
    exact hsq
  have hdiv : (beta (n / d) (scaledCuts d I) : ℝ) ≤ ((C : ℝ) * (beta n I : ℝ)) / √(n : ℝ) :=
    (le_div_iff₀ hsqrt).mpr (by simpa only [mul_comm (√(n : ℝ))] using hprod)
  rw [Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow]
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm (beta n I : ℝ)] using hdiv

/-- An integer comparison using the floor square root suffices for the uniform limit. -/
theorem uniformCycleFraction_of_sqrt_comparison (hidentity : SignedDivisorIdentity)
    {C : ℕ}
    (hcomparison : ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n, ∀ d ∈ nonidentityDivisors n,
      n.sqrt * beta (n / d) (scaledCuts d I) ≤ C * beta n I) :
    UniformCycleFraction := by
  apply uniformCycleFraction_of_square_comparison hidentity (C := 2 * C)
  filter_upwards [hcomparison, eventually_ge_atTop (1 : ℕ)] with n hn hnp
  intro I hI d hd
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hnp
  have hsr : n.sqrt + 1 ≤ 2 * n.sqrt := by omega
  have hlarge : n ≤ (2 * n.sqrt) ^ 2 :=
    (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hsr 2)
  calc
    n * beta (n / d) (scaledCuts d I) ^ 2 ≤ (2 * n.sqrt) ^ 2 * beta (n / d) (scaledCuts d I) ^ 2 :=
      Nat.mul_le_mul_right _ hlarge
    _ = (2 * (n.sqrt * beta (n / d) (scaledCuts d I))) ^ 2 := by rw [← mul_pow, mul_assoc]
    _ ≤ (2 * (C * beta n I)) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (hn I hI d hd)) 2
    _ = (2 * C) ^ 2 * beta n I ^ 2 := by rw [← mul_assoc, mul_pow]

#print axioms signedDivisorIdentity_of_full_int
#print axioms uniformCycleFraction_of_comparison
#print axioms uniformCycleFraction_of_sqrt_comparison

end KiwiLean.Wave50_8
