module

public import KiwiLean.R549.Envelope

@[expose] public section

/-!
# R549: the negative extension dominates the unstructured binomial bound

The successive differences of the coefficients of (1+z)^n are monotone.
A secant from exponent m-d to m therefore dominates all intermediate
integer exponents, which is exactly the required negative-state bound.
-/

namespace KiwiLean.R549

open Polynomial

noncomputable section

private theorem sum_steps (f g : ℕ → ℚ) (step : ∀ i, g i = f (i + 1) - f i) (a n : ℕ) :
    ∑ i ∈ Finset.range n, g (a + i) = f (a + n) - f a := by
  simp only [step]
  simpa only [Nat.add_zero, Nat.add_assoc] using Finset.sum_range_sub (fun i => f (a + i)) n

/-- A nondecreasing sequence of first differences gives discrete chord domination. -/
theorem discrete_chord (f g : ℕ → ℚ) (hg : Monotone g)
    (step : ∀ i, g i = f (i + 1) - f i) (a : ℕ) {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    f (a + k) ≤ (1 - (k : ℚ) / d) * f a + ((k : ℚ) / d) * f (a + d) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hkq : (k : ℚ) ≤ d := by exact_mod_cast hk
  let w : ℚ := (k : ℚ) / d
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := (div_le_one hdq).mpr hkq
  have prefixLe : f (a + k) - f a ≤ (k : ℚ) * g (a + k) := by
    rw [← sum_steps f g step a k]
    calc
      _ ≤ ∑ _ ∈ Finset.range k, g (a + k) :=
        Finset.sum_le_sum (fun i hi => hg (Nat.add_le_add_left (Finset.mem_range.mp hi).le a))
      _ = _ := by simp
  have tailGe : ((d - k : ℕ) : ℚ) * g (a + k) ≤ f (a + d) - f (a + k) := by
    rw [← show a + k + (d - k) = a + d by omega, ← sum_steps f g step (a + k) (d - k)]
    calc
      _ = ∑ _ ∈ Finset.range (d - k), g (a + k) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hg (Nat.le_add_right _ _))
  have balance : (1 - w) * (k : ℚ) = w * ((d - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub hk]
    dsimp [w]
    field_simp [hdq.ne']
  have hp := mul_le_mul_of_nonneg_left prefixLe (sub_nonneg.mpr hw1)
  have ht := mul_le_mul_of_nonneg_left tailGe hw0
  have hb := congrArg (fun z : ℚ => z * g (a + k)) balance
  change f (a + k) ≤ (1 - w) * f a + w * f (a + d)
  linarith only [hp, ht, hb]

/-- The binomial coefficient chord written as a polynomial comparison. -/
theorem u_pow_chord (a : ℕ) {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    CoeffLE (u ^ (a + k)) ((1 - (k : ℚ) / d) • u ^ a + ((k : ℚ) / d) • u ^ (a + d)) := by
  intro t
  let f (i : ℕ) := (u ^ i).coeff t
  let g (i : ℕ) := (u ^ i * X).coeff t
  have diff (i : ℕ) : g i = f (i + 1) - f i := by
    dsimp [f, g]
    rw [pow_succ, show u = 1 + (X : RatPoly) by rfl, mul_add, mul_one, coeff_add, add_sub_cancel_left]
  have monotoneG : Monotone g := by
    apply monotone_nat_of_le_succ
    intro i
    have nonneg : CoeffNonneg (u ^ (i + 1) * X - u ^ i * X) := by
      have stepPoly : u ^ (i + 1) * X - u ^ i * X = u ^ i * X ^ 2 := by
        rw [pow_succ, u]
        ring
      rw [stepPoly]
      exact (u_coeffNonneg.pow i).mul (coeffNonneg_X.pow 2)
    exact coeffLE_iff_sub_nonneg.mpr nonneg t
  simpa only [coeff_add, coeff_smul, smul_eq_mul] using discrete_chord f g monotoneG diff a hd hk

/-- The linear extension on [-d,0] bounds the trivial binomial estimate
with m+x available vertices. -/
theorem negativeEnvelopeDomination {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) (x : ℤ)
    (hlo : -(d : ℤ) ≤ x) (hhi : x ≤ 0) :
    CoeffLE (u ^ ((m : ℤ) + x).toNat) (envelope d m x) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  let k := (x + (d : ℤ)).toNat
  have hkInt : (k : ℤ) = x + d := Int.toNat_of_nonneg (by omega)
  have hk : k ≤ d := by omega
  have hkq : (k : ℚ) = (x : ℚ) + d := by exact_mod_cast hkInt
  have sumIndex : (m - d) + k = ((m : ℤ) + x).toNat := by omega
  have hxd : x ≤ (d : ℤ) := by omega
  have firstJump : jump d m 1 = u ^ m - u ^ (m - d) := by
    rw [jump_succ_factor (j := 0) (by simpa using hm)]
    simp only [zero_add, one_mul, pow_zero, mul_one, increment, mul_sub, ← pow_add,
      Nat.sub_add_cancel hm]
  have secant :
      u ^ m + ((x : ℚ) / d) • (u ^ m - u ^ (m - d)) =
        (1 - (k : ℚ) / d) • u ^ (m - d) + ((k : ℚ) / d) • u ^ m := by
    rw [hkq]
    match_scalars <;> field_simp [hdq.ne'] <;> ring
  rw [envelope, interpolationEnvelope_first_line hd hm (by exact_mod_cast hxd), firstJump, secant, ← sumIndex]
  simpa only [Nat.sub_add_cancel hm] using u_pow_chord (m - d) hd hk

end

end KiwiLean.R549
