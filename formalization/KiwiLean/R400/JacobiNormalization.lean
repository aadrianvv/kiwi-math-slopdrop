module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400: a normalization point for the Jacobi identity

The two-variable product and bilateral series agree at one specific
auxiliary point. If the smaller nome is Q = exp η, take q = exp(3η/2)
and z = -exp(-η/2). The three product factors are exactly the Euler
factors with exponents 3n+1, 3n+2 and 3n+3. The series index j gives
the pentagonal exponent j(3j-1)/2 with sign (-1)^j.

This fixes the scalar in a quasi-periodic uniqueness proof, but does
not itself identify the product and series at arbitrary auxiliary z.
-/

namespace KiwiLean.R400.JacobiNormalization

open Finset Filter
noncomputable section

/-- The bilateral series term q^(j²) z^j. The log nome is used only
to specify q and does not require a branch of a complex power. -/
def bilateralTerm (logNome z : ℂ) (j : ℤ) : ℂ :=
  Complex.exp ((j : ℂ) ^ 2 * logNome) * z ^ j

def bilateralTheta (logNome z : ℂ) : ℂ := ∑' j : ℤ, bilateralTerm logNome z j

def evenFactor (logNome : ℂ) (n : ℕ) : ℂ := 1 - Complex.exp logNome ^ (2 * n + 2)

def plusFactor (logNome z : ℂ) (n : ℕ) : ℂ := 1 + z * Complex.exp logNome ^ (2 * n + 1)

def JacobiProductAt (logNome z : ℂ) : ℂ :=
  (∏' n : ℕ, evenFactor logNome n) * ((∏' n : ℕ, plusFactor logNome z n) *
    (∏' n : ℕ, plusFactor logNome z⁻¹ n))

def normalizingPoint (η : ℂ) : ℂ := -Complex.exp (-η / 2)

theorem bilateralTerm_at_pentagonal (η : ℂ) (j : ℤ) :
    bilateralTerm (3 * η / 2) (normalizingPoint η) j =
      (j.negOnePow : ℂ) * Complex.exp η ^ pentagonal j := by
  have castP : (2 : ℂ) * (pentagonal j : ℂ) = (j : ℂ) * (3 * (j : ℂ) - 1) := by
    exact_mod_cast two_mul_natCast_pentagonal j
  have exponent : (j : ℂ) ^ 2 * (3 * η / 2) + (j : ℂ) * (-η / 2) =
      (pentagonal j : ℂ) * η := by linear_combination (η / 2) * (-castP)
  have sign : normalizingPoint η = (-1 : ℂ) * Complex.exp (-η / 2) := by
    simp [normalizingPoint]
  rw [bilateralTerm, sign, mul_zpow, Int.coe_negOnePow, ← Complex.exp_int_mul,
    ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add, exponent]
  congr 1
  cases j with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, ← inv_pow]

theorem bilateralTheta_at_pentagonal (η : ℂ) :
    bilateralTheta (3 * η / 2) (normalizingPoint η) = eulerFunction (Complex.exp η) := by
  rw [bilateralTheta, eulerFunction_eq_tsum_pentagonal]
  exact tsum_congr (bilateralTerm_at_pentagonal η)

private theorem euler_tprod_split_three {Q : ℂ} (hq : ‖Q‖ < 1) :
    (∏' n : ℕ, (1 - Q ^ (n + 1))) =
      (∏' n : ℕ, (1 - Q ^ (3 * n + 3))) *
        ((∏' n : ℕ, (1 - Q ^ (3 * n + 1))) * (∏' n : ℕ, (1 - Q ^ (3 * n + 2)))) := by
  let f : ℕ → ℂ := fun n => (1 - Q ^ (n + 1))
  let f₁ : ℕ → ℂ := fun n => f (3 * n)
  let f₂ : ℕ → ℂ := fun n => f (3 * n + 1)
  let f₃ : ℕ → ℂ := fun n => f (3 * n + 2)
  have a : ∀ n : ℕ, (∏ j ∈ range (3 * n), f j) =
      (∏ j ∈ range n, f₃ j) * ((∏ j ∈ range n, f₁ j) * (∏ j ∈ range n, f₂ j)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hi : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by omega
      simp only [hi, prod_range_succ, ih, f₁, f₂, f₃]
      rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega]
      ac_rfl
  have hf : Multipliable f := (hasProd_eulerFunction hq).multipliable
  have residue (r : ℕ) : Multipliable (fun n : ℕ => 1 - Q ^ (3 * n + r)) := by
    have injective : Function.Injective (fun n : ℕ => 3 * n + r) := by
      intro i j hij
      change 3 * i + r = 3 * j + r at hij
      omega
    apply multipliable_one_sub_of_summable
    have geo := (summable_geometric_of_lt_one (norm_nonneg Q) hq).comp_injective injective
    simpa only [norm_pow, Function.comp_def] using geo
  have hf₁ : Multipliable f₁ := residue 1
  have hf₂ : Multipliable f₂ := residue 2
  have hf₃ : Multipliable f₃ := residue 3
  have ht : Tendsto (fun n : ℕ => 3 * n) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, n ≤ 3 * n from fun n => by omega) tendsto_id
  have lhs := hf.hasProd.tendsto_prod_nat.comp ht
  have rhs := hf₃.hasProd.tendsto_prod_nat.mul (hf₁.hasProd.tendsto_prod_nat.mul hf₂.hasProd.tendsto_prod_nat)
  have same : (∏' n, f n) = (∏' n, f₃ n) * ((∏' n, f₁ n) * (∏' n, f₂ n)) :=
    tendsto_nhds_unique (by simpa only [Function.comp_def, a] using lhs) rhs
  exact same

private theorem evenFactor_at_pentagonal (η : ℂ) (n : ℕ) :
    evenFactor (3 * η / 2) n = 1 - Complex.exp η ^ (3 * n + 3) := by
  rw [evenFactor, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

private theorem plusFactor_at_pentagonal (η : ℂ) (n : ℕ) :
    plusFactor (3 * η / 2) (normalizingPoint η) n = 1 - Complex.exp η ^ (3 * n + 1) := by
  rw [plusFactor, normalizingPoint, neg_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← sub_eq_add_neg]
  push_cast
  congr 2
  ring

private theorem plusFactor_inv_at_pentagonal (η : ℂ) (n : ℕ) :
    plusFactor (3 * η / 2) (normalizingPoint η)⁻¹ n = 1 - Complex.exp η ^ (3 * n + 2) := by
  rw [plusFactor, normalizingPoint, inv_neg, ← Complex.exp_neg, neg_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← sub_eq_add_neg]
  push_cast
  congr 2
  ring

theorem JacobiProductAt_pentagonal (η : ℂ) (hq : ‖Complex.exp η‖ < 1) :
    JacobiProductAt (3 * η / 2) (normalizingPoint η) = eulerFunction (Complex.exp η) := by
  simp only [JacobiProductAt, evenFactor_at_pentagonal, plusFactor_at_pentagonal,
    plusFactor_inv_at_pentagonal]
  rw [eulerFunction_eq_tprod hq, euler_tprod_split_three hq]

theorem normalized_product_matches_series (η : ℂ) (hq : ‖Complex.exp η‖ < 1) :
    JacobiProductAt (3 * η / 2) (normalizingPoint η) =
      bilateralTheta (3 * η / 2) (normalizingPoint η) :=
  (JacobiProductAt_pentagonal η hq).trans (bilateralTheta_at_pentagonal η).symm

theorem normalization_value_ne_zero (η : ℂ) (hq : ‖Complex.exp η‖ < 1) :
    bilateralTheta (3 * η / 2) (normalizingPoint η) ≠ 0 := by
  rw [bilateralTheta_at_pentagonal, eulerFunction_eq_tprod hq]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n
    rw [← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    intro h
    have hp := pow_lt_one₀ (norm_nonneg (Complex.exp η)) hq (show n + 1 ≠ 0 by omega)
    rw [← norm_pow, ← h, norm_one] at hp
    exact lt_irrefl _ hp
  · simpa only [norm_neg, norm_pow] using (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg (Complex.exp η)) hq)

/-! ## Shift the two-variable functions without cancelling a zero factor -/

theorem plusFactor_tail_multipliable (L z : ℂ) (k : ℕ) (hq : ‖Complex.exp L‖ < 1) :
    Multipliable (fun n : ℕ => plusFactor L z (n + k)) := by
  apply multipliable_one_add_of_summable
    (f := fun n : ℕ => z * Complex.exp L ^ (2 * (n + k) + 1))
  have h : Function.Injective (fun n : ℕ => 2 * (n + k) + 1) := by
    intro a b ab
    change 2 * (a + k) + 1 = 2 * (b + k) + 1 at ab
    omega
  simpa only [norm_mul, norm_pow, Function.comp_def] using
    ((summable_geometric_of_lt_one (norm_nonneg _) hq).comp_injective h).mul_left ‖z‖

theorem plusFactor_multipliable (L z : ℂ) (hq : ‖Complex.exp L‖ < 1) :
    Multipliable (plusFactor L z) := by
  simpa only [Nat.add_zero] using plusFactor_tail_multipliable L z 0 hq

/-- Multiplicative recurrence for the product. The proof does not divide
by 1+qz, so remains valid at the shared prescribed zeros. -/
theorem jacobiProduct_shift (L z : ℂ) (hq : ‖Complex.exp L‖ < 1) (hz : z ≠ 0) :
    JacobiProductAt L (Complex.exp L ^ 2 * z) =
      (Complex.exp L * z)⁻¹ * JacobiProductAt L z := by
  let q : ℂ := Complex.exp L
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have nextPow (n : ℕ) : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  have plus (n : ℕ) : plusFactor L (q ^ 2 * z) n = plusFactor L z (n + 1) := by
    unfold plusFactor
    change 1 + q ^ 2 * z * q ^ (2 * n + 1) = 1 + z * q ^ (2 * (n + 1) + 1)
    rw [nextPow, pow_add]
    ring
  have minus (n : ℕ) : plusFactor L (q ^ 2 * z)⁻¹ (n + 1) = plusFactor L z⁻¹ n := by
    unfold plusFactor
    change 1 + (q ^ 2 * z)⁻¹ * q ^ (2 * (n + 1) + 1) = 1 + z⁻¹ * q ^ (2 * n + 1)
    rw [nextPow, pow_add]
    field_simp [hq0, hz]
  have leading : plusFactor L (q ^ 2 * z)⁻¹ 0 = 1 + (q * z)⁻¹ := by
    change 1 + (q ^ 2 * z)⁻¹ * q ^ 1 = 1 + (q * z)⁻¹
    rw [pow_one]
    field_simp [hq0, hz]
  have commonLeading : plusFactor L z 0 = 1 + q * z := by
    change 1 + z * q ^ 1 = 1 + q * z
    rw [pow_one, mul_comm z q]
  change JacobiProductAt L (q ^ 2 * z) = (q * z)⁻¹ * JacobiProductAt L z
  unfold JacobiProductAt
  simp_rw [plus]
  have shiftedProduct : (∏' n : ℕ, plusFactor L (q ^ 2 * z)⁻¹ n) =
      plusFactor L (q ^ 2 * z)⁻¹ 0 * (∏' n : ℕ, plusFactor L (q ^ 2 * z)⁻¹ (n + 1)) :=
    tprod_eq_zero_mul' (f := plusFactor L (q ^ 2 * z)⁻¹)
      (plusFactor_tail_multipliable L (q ^ 2 * z)⁻¹ 1 hq)
  rw [shiftedProduct]
  simp_rw [minus, leading]
  have unshiftedProduct : (∏' n : ℕ, plusFactor L z n) =
      plusFactor L z 0 * (∏' n : ℕ, plusFactor L z (n + 1)) :=
    tprod_eq_zero_mul' (f := plusFactor L z) (plusFactor_tail_multipliable L z 1 hq)
  rw [unshiftedProduct, commonLeading]
  have bracket : 1 + (q * z)⁻¹ = (q * z)⁻¹ * (1 + q * z) := by
    field_simp [hq0, hz]
    ring
  rw [bracket]
  ring

/-- The matching shift of the bilateral series, by the exact integer
index substitution j ↦ j+1. -/
theorem bilateralTheta_shift (L z : ℂ) (hz : z ≠ 0) :
    bilateralTheta L (Complex.exp L ^ 2 * z) =
      (Complex.exp L * z)⁻¹ * bilateralTheta L z := by
  have q0 := Complex.exp_ne_zero L
  have q2 : Complex.exp L ^ 2 = Complex.exp (2 * L) := (Complex.exp_nat_mul L 2).symm
  have term (j : ℤ) :
      bilateralTerm L (Complex.exp L ^ 2 * z) j =
        (Complex.exp L * z)⁻¹ * bilateralTerm L z (j + 1) := by
    rw [bilateralTerm, bilateralTerm, q2, mul_zpow, ← Complex.exp_int_mul,
      zpow_add₀ hz, zpow_one, Int.cast_add, Int.cast_one]
    have expEq : Complex.exp (((j : ℂ) + 1) ^ 2 * L) =
        Complex.exp ((j : ℂ) ^ 2 * L) * Complex.exp ((j : ℂ) * (2 * L)) * Complex.exp L := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [expEq]
    field_simp [q0, hz]
  unfold bilateralTheta
  rw [tsum_congr term, tsum_mul_left]
  congr 1
  exact (Equiv.addRight (1 : ℤ)).tsum_eq _


end
end KiwiLean.R400.JacobiNormalization
