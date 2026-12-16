import KiwiLean.R199.PairObjective

/-!
# Strict deficit in the quadratic objective

Extra primes below the Hall cutoff incur a quadratic penalty from
the slope of the first variation. Missing primes above the square
root have a uniform linear cost. The remaining discrepancy is
controlled by a square, since all low pairs are admissible.
-/

namespace KiwiLean.R199.Upper

open Finset
noncomputable section

def tail (P : Finset ℕ) (p : ℕ) := P.filter fun q => p ≤ q

private theorem triangle_mass (B : Finset ℕ) :
    (mass B)^2 ≤ 2 * ∑ p ∈ B, (p:ℝ)⁻¹ * mass (tail B p) := by
  let f := fun p q : ℕ => if p ≤ q then (p:ℝ)⁻¹ * (q:ℝ)⁻¹ else 0
  have side (p : ℕ) : (p:ℝ)⁻¹ * mass (tail B p) = ∑ q ∈ B, f p q := by
    simp only [tail, mass, f, mul_sum, sum_filter, mul_ite, mul_zero]
  simp_rw [side]
  rw [mass, sq, sum_mul_sum, two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  unfold f
  rcases le_total p q with h|h
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by split <;> positivity)
  · rw [ite_eq_left h, mul_comm ((q:ℝ)⁻¹)]
    exact le_add_of_nonneg_left (by split <;> positivity)

private theorem add_cost {N : ℕ} {B T : Finset ℕ} {δ : ℝ}
    (margin : ∀ p ∈ B, 1/2 + mass (tail B p)/4 - δ ≤ mass (row N T p)) :
    mass B - 2*pair N B T ≤ 2*δ*mass B - (mass B)^2/4 := by
  have h : (∑ p ∈ B, (p:ℝ)⁻¹ * (1/2 + mass (tail B p)/4 - δ)) ≤ pair N B T :=
    sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (margin p hp) (by positivity))
  simp only [mul_sub, mul_add, ← mul_div_assoc, mul_one, sum_sub_distrib,
    sum_add_distrib, ← sum_div, ← sum_mul] at h
  have le := triangle_mass B
  unfold mass at h le ⊢
  linarith

private theorem drop_cost {N : ℕ} {D T : Finset ℕ} {δ : ℝ}
    (margin : ∀ p ∈ D, mass (row N T p) ≤ 1/2 + δ) :
    2*pair N D T - mass D ≤ 2*δ*mass D := by
  have h : pair N D T ≤ ∑ p ∈ D, (p:ℝ)⁻¹ * (1/2 + δ) :=
    sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (margin p hp) (by positivity))
  rw [← sum_mul] at h
  unfold mass
  linarith

/-- All input conditions concern simple rows of the objective or
reciprocal sums. No asymptotic approximation is used in this lemma. -/
theorem penalty {N : ℕ} {P T : Finset ℕ} {δ : ℝ}
    (pos : 0 ≤ δ)
    (bsmall : ∀ p ∈ P \ T, p*p ≤ N)
    (total : mass (P \ T) + mass (low N T) ≤ 9/20)
    (size : mass (P \ T) + mass (low N (T \ P)) ≤ 3)
    (extra : ∀ p ∈ P \ T, 1/2 + mass (tail (P \ T) p)/4 - δ ≤ mass (row N T p))
    (miss : ∀ p ∈ T, mass (row N T p) ≤ 1/2 + δ) :
    objective N P + (mass (P \ T))^2/4 +
      (mass (P \ T) - mass (low N (T \ P)))^2 + mass (high N (T \ P))/10 ≤
        objective N T + 6*δ := by
  let B := P \ T
  let D := T \ P
  let L := low N D
  let H := high N D
  have ls : L ⊆ D := filter_subset _ _
  have small : ∀ p ∈ L, p*p ≤ N := fun _ h => (mem_filter.mp h).2
  have large : ∀ p ∈ H, N < p*p := fun _ h => (mem_filter.mp h).2
  obtain ⟨decomp, disj⟩ := split N D
  have hmass : mass D = mass L + mass H := by rw [← mass_union disj, decomp]
  have hdt : pair N D T = pair N L T + pair N H T := by rw [← pair_left disj, decomp]
  have hbd : pair N B D = pair N B L + pair N H B := by
    rw [pair_comm N H B, ← pair_right disj, decomp]
  have hdd : mass L * mass L ≤ pair N D D := by
    rw [← pair_exact small small]
    exact (pair_mono ls N L).trans (by rw [pair_comm]; exact pair_mono ls N D)
  have hlo := drop_cost (D := L) (fun p hp => miss p (mem_sdiff.mp (ls hp)).1)
  have hhi := pair_high large T
  have hhb : pair N H B ≤ mass H * mass B :=
    (pair_high large B).trans (mul_le_mul_of_nonneg_left
      (mass_mono (filter_subset _ _)) (mass_nonneg _))
  have hi := mul_le_mul_of_nonneg_left total (mass_nonneg H)
  have err := mul_le_mul_of_nonneg_left size pos
  linarith only [variation N P T, hmass, hdt, hbd, hdd, hlo, hhi, hhb, hi, err,
    add_cost extra, pair_exact bsmall bsmall, pair_exact bsmall small]

theorem penalty_gap {b l h η : ℝ} (bp : 0 ≤ b) (lp : 0 ≤ l) (hp : 0 ≤ h)
    (ep : 0 < η) (es : η ≤ 1)
    (small : b^2/4 + (b-l)^2 + h/10 ≤ η^2/400) : b+l+h ≤ η := by
  have bnd : b ≤ η/10 := by nlinarith [sq_nonneg (b-l)]
  have lnd : l ≤ b+η/10 := by nlinarith [sq_nonneg b]
  have hnd : h ≤ η/10 := by nlinarith [sq_nonneg b, sq_nonneg (b-l)]
  linarith

end
end KiwiLean.R199.Upper
