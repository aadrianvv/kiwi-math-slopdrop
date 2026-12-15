import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# No-carry packed cyclic multiplication

In base B, encode finite rows as little-endian natural numbers. Multiplying
the encodings modulo B^n − 1 wraps powers at index n. A uniform strict
bound on the nonnegative cyclic coefficients both prevents carrying and
rules out the all-B−1 encoding of the modulus itself.
-/

set_option autoImplicit false

namespace KiwiLean.R400.RadixCyclicDigits

open Finset

/-- Little-endian positional encoding of the entire row, including zero slots. -/
def pack {n : ℕ} (B : ℕ) (row : Fin n → ℕ) : ℕ :=
  Nat.ofDigits B (List.ofFn row)

/-- Read the digit at an ordinary natural-number index. -/
def digit (B packed index : ℕ) : ℕ := packed / B ^ index % B

/-- Multiply and take the ordinary, canonical residue modulo B^n − 1. -/
def cyclicResidue {n : ℕ} (B : ℕ) (a b : Fin n → ℕ) : ℕ :=
  (pack B a * pack B b) % (B ^ n - 1)

/-- The same subtraction orientation as the fixed twenty-slot majorant routine. -/
def cyclicCoeff {n : ℕ} [NeZero n] (a b : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∑ j : Fin n, a j * b (r - j)

theorem pack_eq_sum (B : ℕ) {n : ℕ} (row : Fin n → ℕ) :
    pack B row = ∑ i : Fin n, row i * B ^ i.val := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    change row 0 + B * pack B (fun i : Fin n => row i.succ) = _
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ac_rfl

/-- When every list digit can be incremented without carrying, increment
just the least significant digit. This excludes the all-B−1 residue. -/
private theorem ofDigits_lt_modulus {B n : ℕ} (base : 1 < B) (lengthPositive : 0 < n)
    (xs : List ℕ) (lengthEq : xs.length = n) (small : ∀ x ∈ xs, x + 1 < B) :
    Nat.ofDigits B xs < B ^ n - 1 := by
  cases xs with
  | nil => simp at lengthEq; omega
  | cons head tail =>
    have bumped : ∀ x ∈ (head + 1) :: tail, x < B := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact small _ List.mem_cons_self
      · exact lt_trans (Nat.lt_succ_self _) (small _ (List.mem_cons_of_mem _ ht))
    have h := Nat.ofDigits_lt_base_pow_length base bumped
    have sameLength : ((head + 1) :: tail).length = n := lengthEq
    rw [sameLength, Nat.ofDigits_cons] at h
    rw [Nat.ofDigits_cons]
    omega

private theorem pack_digit {B n : ℕ} (base : 1 < B) (row : Fin n → ℕ)
    (small : ∀ i, row i < B) (i : Fin n) :
    digit B (pack B row) i.val = row i := by
  have listSmall : ∀ x ∈ List.ofFn row, x < B := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact small j
  have head : ((List.ofFn row).drop i.val).head! = row i := by
    rw [List.head!_eq_getElem!, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    simp [i.isLt]
  rw [digit, pack, Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by omega) _ listSmall,
    Nat.ofDigits_mod_eq_head!, head, Nat.mod_eq_of_lt (small i)]

/-- For this modulus, monomials with exponents congruent modulo n have
the same residue. The identity B^n ≡ 1 is used before reading any digit. -/
private theorem power_wrap_modEq {B n : ℕ} (base : 1 < B) (i j : Fin n) :
    B ^ (i.val + j.val) ≡ B ^ (i + j).val [MOD B ^ n - 1] := by
  have hp : 1 ≡ B ^ n [MOD B ^ n - 1] :=
    Nat.modEq_of_dvd' (by have := Nat.pow_pos (a := B) (n := n) (by omega); omega) (dvd_refl _)
  let k := i.val + j.val
  have factor : B ^ k = B ^ (k % n) * (B ^ n) ^ (k / n) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have congruence : B ^ k ≡ B ^ (k % n) [MOD B ^ n - 1] := by
    rw [factor]
    simpa only [one_pow, mul_one] using (hp.symm.pow (k / n)).mul_left (B ^ (k % n))
  simpa only [k, Fin.val_add] using congruence

private theorem cyclic_reindex (B : ℕ) {n : ℕ} [NeZero n] (a b : Fin n → ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, (a i * b j) * B ^ (i + j).val) =
      ∑ r : Fin n, cyclicCoeff a b r * B ^ r.val := by
  calc
    _ = ∑ i : Fin n, ∑ r : Fin n, (a i * b (r - i)) * B ^ r.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
      change (a i * b j) * B ^ (i + j).val =
        (a i * b (i + j - i)) * B ^ (i + j).val
      rw [add_sub_cancel_left]
    _ = ∑ r : Fin n, ∑ i : Fin n, (a i * b (r - i)) * B ^ r.val := Finset.sum_comm
    _ = _ := by simp only [cyclicCoeff, Finset.sum_mul]

theorem pack_mul_modEq {n : ℕ} [NeZero n] {B : ℕ} (base : 1 < B)
    (a b : Fin n → ℕ) :
    pack B a * pack B b ≡ pack B (cyclicCoeff a b) [MOD B ^ n - 1] := by
  simp only [pack_eq_sum]
  rw [← cyclic_reindex, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Nat.ModEq.sum fun i _ => Nat.ModEq.sum fun j _ => ?_
  have factor : (a i * B ^ i.val) * (b j * B ^ j.val) =
      (a i * b j) * B ^ (i.val + j.val) := by
    rw [pow_add]
    ac_rfl
  rw [factor]
  exact (power_wrap_modEq base i j).mul_left (a i * b j)

/-- A simple uniform bound on each actual cyclic coefficient. -/
theorem cyclicCoeff_le {n U V : ℕ} [NeZero n] {a b : Fin n → ℕ}
    (boundA : ∀ i, a i ≤ U) (boundB : ∀ j, b j ≤ V) (r : Fin n) :
    cyclicCoeff a b r ≤ n * U * V := by
  calc
    _ ≤ ∑ _ : Fin n, U * V := Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul (boundA j) (boundB (r - j))
    _ = _ := by simp [Nat.mul_assoc]

/-- The canonical result is exactly the encoding, not just congruent to
it. The extra unit in the uniform bound excludes the ambiguous modulus. -/
theorem cyclicResidue_eq_pack {n B U V : ℕ} [NeZero n] (a b : Fin n → ℕ)
    (boundA : ∀ i, a i ≤ U) (boundB : ∀ j, b j ≤ V)
    (noCarry : n * U * V + 1 < B) :
    cyclicResidue B a b = pack B (cyclicCoeff a b) := by
  have base : 1 < B := by omega
  have canonical : pack B (cyclicCoeff a b) < B ^ n - 1 := by
    apply ofDigits_lt_modulus base (NeZero.pos n) _ List.length_ofFn
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (Nat.add_le_add_right (cyclicCoeff_le boundA boundB i) 1).trans_lt noCarry
  calc
    cyclicResidue B a b = pack B (cyclicCoeff a b) % (B ^ n - 1) :=
      pack_mul_modEq base a b
    _ = _ := Nat.mod_eq_of_lt canonical

/-- Canonical residue extraction gives the true natural-number cyclic
coefficient at every slot; no floating point or output saturation enters. -/
theorem cyclicResidue_digit {n B U V : ℕ} [NeZero n] (a b : Fin n → ℕ)
    (boundA : ∀ i, a i ≤ U) (boundB : ∀ j, b j ≤ V)
    (noCarry : n * U * V + 1 < B) (r : Fin n) :
    digit B (cyclicResidue B a b) r.val = cyclicCoeff a b r := by
  rw [cyclicResidue_eq_pack a b boundA boundB noCarry]
  apply pack_digit (by omega)
  intro i
  exact (cyclicCoeff_le boundA boundB i).trans_lt (by omega)

end KiwiLean.R400.RadixCyclicDigits
