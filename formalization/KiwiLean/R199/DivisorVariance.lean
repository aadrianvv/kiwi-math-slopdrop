import KiwiLean.R199.PrimeCoordinates
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# An elementary divisor variance bound for an arbitrary set of primes

For the uniform measure on the integers in (0,X], the second moment
of the number of distinct selected prime divisors costs only the
diagonal plus the square of the reciprocal mass. We keep the floor
errors in the first moment, so no cutoff on the selected primes is
needed for the exceptional-mass estimate.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹

def multiples (E : Finset ℕ) (p : ℕ) := E.filter fun n => p ∣ n

def weight (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P :=
  sum_nonneg (fun _ _ => by positivity)

theorem mass_mono {P Q : Finset ℕ} (h : P ⊆ Q) : mass P ≤ mass Q :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem multiples_card (X : ℝ) (p : ℕ) :
    (multiples (segment ⌊X⌋₊) p).card = ⌊X/p⌋₊ := by
  have seg (n : ℕ) : segment n = Ioc 0 n := by
    ext x; simp [segment, Nat.lt_iff_add_one_le]
  rw [multiples, seg, Nat.Ioc_filter_dvd_card_eq_div, Nat.floor_div_natCast]

theorem weight_sum (E P : Finset ℕ) :
    ∑ n ∈ E, weight P n = ∑ p ∈ P, ((multiples E p).card:ℝ) := by
  unfold weight multiples
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weight_lower (X : ℝ) (P : Finset ℕ) :
    X * mass P - P.card ≤ ∑ n ∈ segment ⌊X⌋₊, weight P n := by
  rw [weight_sum, mass, mul_sum]
  have c : (P.card:ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
  rw [c, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  rw [multiples_card, ← div_eq_mul_inv]
  linarith [Nat.lt_floor_add_one (X/p)]

private theorem pairs {X : ℝ} (pos : 0 ≤ X) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ((multiples (multiples (segment ⌊X⌋₊) p) q).card:ℝ) ≤
      X * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ + if q = p then X * (p:ℝ)⁻¹ else 0 := by
  by_cases e : q = p
  · subst q
    have le : (multiples (multiples (segment ⌊X⌋₊) p) p).card ≤
        (multiples (segment ⌊X⌋₊) p).card := card_le_card (filter_subset _ _)
    rw [ite_eq_left rfl]
    refine (Nat.cast_le.mpr le).trans ?_
    rw [multiples_card]
    exact (Nat.floor_le (by positivity)).trans (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_left (by positivity))
  · have sub : multiples (multiples (segment ⌊X⌋₊) p) q ⊆ multiples (segment ⌊X⌋₊) (p*q) := by
      intro n hn
      obtain ⟨pn, qn⟩ := mem_filter.mp hn
      obtain ⟨mem, pd⟩ := mem_filter.mp pn
      exact mem_filter.mpr ⟨mem, (Nat.coprime_primes hp hq).mpr (Ne.symm e)
        |>.mul_dvd_of_dvd_of_dvd pd qn⟩
    rw [ite_eq_right e, add_zero]
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    rw [multiples_card, Nat.cast_mul, div_eq_mul_inv, mul_inv, ← mul_assoc]
    exact Nat.floor_le (by positivity)

theorem weight_square_upper {X : ℝ} (pos : 0 ≤ X) {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ segment ⌊X⌋₊, (weight P n)^2 ≤ X * (mass P)^2 + X * mass P := by
  have split (n : ℕ) : (weight P n)^2 =
      ∑ p ∈ P, if p ∣ n then weight P n else 0 := by
    rw [pow_two]
    conv_lhs => lhs; rw [weight]
    rw [sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
  simp_rw [split]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, (X * (p:ℝ)⁻¹ * mass P + X * (p:ℝ)⁻¹) := by
      apply sum_le_sum
      intro p hp
      rw [← sum_filter]
      change ∑ n ∈ multiples (segment ⌊X⌋₊) p, weight P n ≤ _
      rw [weight_sum]
      refine (sum_le_sum (fun q hq => pairs pos (primes p hp) (primes q hq))).trans_eq ?_
      rw [sum_add_distrib, sum_ite_eq' _ p, ite_eq_left hp, ← mul_sum]
      rfl
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, mass, pow_two]
      ring

theorem weight_variance {X : ℝ} (pos : 0 ≤ X) {P : Finset ℕ}
    (sub : P ⊆ Nat.primesLE ⌊X⌋₊) :
    ∑ n ∈ segment ⌊X⌋₊, (weight P n - mass P)^2 ≤ 3 * X * mass P := by
  have nonneg := mass_nonneg P
  have bound : (P.card:ℝ) ≤ X := by
    have s : P ⊆ segment ⌊X⌋₊ := by
      intro p hp
      obtain ⟨hi, prime⟩ := Nat.mem_primesLE.mp (sub hp)
      exact mem_Icc.mpr ⟨prime.pos, hi⟩
    exact (Nat.cast_le.mpr ((card_le_card s).trans_eq (card_segment _))).trans (Nat.floor_le pos)
  have lower : X * mass P - X ≤ ∑ n ∈ segment ⌊X⌋₊, weight P n :=
    (sub_le_sub_left bound _).trans (weight_lower _ _)
  have upper := weight_square_upper pos (fun p hp => Nat.prime_of_mem_primesLE (sub hp))
  have eq (n : ℕ) : (weight P n - mass P)^2 =
      (weight P n)^2 - (2*mass P)*weight P n + (mass P)^2 := by ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_segment]
  linarith [mul_le_mul_of_nonneg_left lower nonneg,
    mul_le_mul_of_nonneg_right (Nat.floor_le pos) (sq_nonneg (mass P))]

/-- At every selected prime a disproportionate part of E consists
of multiples. Then the reciprocal mass of all such primes is bounded
only in terms of the excess, not in terms of X. -/
theorem exceptional_mass {E P : Finset ℕ} {X b δ : ℝ} (pos : 0 < X)
    (sub : E ⊆ segment ⌊X⌋₊) (few : (E.card:ℝ) ≤ b*X)
    (primes : P ⊆ Nat.primesLE ⌊X⌋₊) (gap : 0 < δ)
    (over : ∀ p ∈ P, (b+δ)*(X/p) ≤ ((multiples E p).card:ℝ)) :
    mass P ≤ 3/δ^2 := by
  let L := mass P
  have nonneg : 0 ≤ L := mass_nonneg _
  have deficit : δ*X*L ≤ ∑ n ∈ E, (weight P n - L) := by
    rw [sum_sub_distrib, weight_sum, sum_const, nsmul_eq_mul]
    have sum := sum_le_sum over
    simp_rw [div_eq_mul_inv, ← mul_assoc] at sum
    rw [← mul_sum] at sum
    change (b+δ)*X*L ≤ _ at sum
    linarith [mul_le_mul_of_nonneg_right few nonneg]
  have var : ∑ n ∈ E, (weight P n - L)^2 ≤ 3*X*L :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans (weight_variance pos.le primes)
  have upper : (E.card:ℝ) ≤ X :=
    (Nat.cast_le.mpr ((card_le_card sub).trans_eq (card_segment _))).trans (Nat.floor_le pos.le)
  have cs : ∑ n ∈ E, (2*δ*L)*(weight P n-L) ≤
      ∑ n ∈ E, ((weight P n-L)^2 + (δ*L)^2) := by
    refine sum_le_sum (fun n _ => ?_)
    nlinarith [sq_nonneg (weight P n-L-δ*L)]
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at cs
  rcases nonneg.eq_or_lt with eq | lt
  · change L ≤ _
    rw [← eq]
    positivity
  change L ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos pos lt)
  linarith [mul_le_mul_of_nonneg_left deficit (show 0 ≤ 2*δ*L by positivity),
    mul_le_mul_of_nonneg_right upper (sq_nonneg (δ*L))]

end
end KiwiLean.R199
