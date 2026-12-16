import KiwiLean.R199.DivisorPairs

/-!
# First two finite inclusion-exclusion bounds at every scale
-/

namespace KiwiLean.R199.Crossing

open Finset
noncomputable section

def floorSum (P : Finset ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ P, (⌊X/p⌋₊:ℝ)

theorem weight_floor (P : Finset ℕ) (X : ℝ) :
    ∑ n ∈ segment ⌊X⌋₊, weight P n = floorSum P X := by
  rw [weight_sum, floorSum]
  simp_rw [multiples_card]

theorem initial_prime {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (X : ℝ) :
    initial P X ⊆ Nat.primesLE ⌊X⌋₊ := by
  intro p hp
  obtain ⟨mem, high⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor high,pr p mem⟩

theorem floor_initial {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (X : ℝ) :
    floorSum (initial P X) X = floorSum P X := by
  apply sum_subset (filter_subset _ _)
  intro p hp notin
  have gt : X < p := lt_of_not_ge (fun h => notin (mem_filter.mpr ⟨hp,h⟩))
  have pos : 0 < (p:ℝ) := by exact_mod_cast (pr p hp).pos
  rw [Nat.floor_eq_zero.mpr ((div_lt_one pos).mpr gt),Nat.cast_zero]

theorem floor_bounds {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {X : ℝ} (xp : 0 < X) :
    X * mass (initial P X) - (Nat.primesLE ⌊X⌋₊).card ≤ floorSum P X ∧
    floorSum P X ≤ X * mass (initial P X) := by
  rw [← floor_initial pr]
  constructor
  · rw [← weight_floor]
    exact (sub_le_sub_left (Nat.cast_le.mpr (card_le_card (initial_prime pr X))) _).trans
      (weight_lower _ _)
  · rw [mass, mul_sum]
    apply sum_le_sum
    intro p _
    rw [← div_eq_mul_inv]
    exact Nat.floor_le (by positivity)

theorem pair_floor (P : Finset ℕ) (X : ℝ) :
    ∑ n ∈ segment ⌊X⌋₊, pairWeight P n = ∑ p ∈ P, floorSum P (X/p) := by
  unfold pairWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_boole]
  change ((multiples (segment ⌊X⌋₊) (p*q)).card : ℝ) = _
  rw [multiples_card,Nat.cast_mul,div_div]

theorem pair_upper {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {X : ℝ} (xp : 0 < X) :
    ∑ n ∈ segment ⌊X⌋₊, pairWeight P n ≤ X * I₂ P X / 4 := by
  rw [pair_floor, I₂, ← mul_assoc, mul_comm X, mul_assoc, mul_div_cancel_left₀ _ (by norm_num),
    mul_sum]
  apply sum_le_sum
  intro p hp
  have pp : 0 < (p:ℝ) := by exact_mod_cast (pr p hp).pos
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact (floor_bounds pr (div_pos xp pp)).2

theorem basic {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {X : ℝ} (xp : 0 < X) :
    1 - I₁ P X - 1/X ≤ (Sign.mark P).avg X ∧
    (Sign.mark P).avg X ≤ 1 - I₁ P X + I₂ P X/2 + 2*((Nat.primesLE ⌊X⌋₊).card:ℝ)/X := by
  obtain ⟨lo,hi⟩ := floor_bounds pr xp
  rw [← weight_floor] at lo hi
  unfold Sign.avg I₁
  constructor
  · have lower := sum_le_sum (s := segment ⌊X⌋₊) (fun n _ => single_point_lower P n)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_segment, mul_one, ← mul_sum] at lower
    rw [le_div_iff₀ xp,sub_mul,div_mul_cancel₀ _ xp.ne']
    linarith [Nat.lt_floor_add_one X]
  · have upper := sum_le_sum (s := segment ⌊X⌋₊) (fun n hn =>
      single_point_upper pr (mem_Icc.mp hn).1)
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_segment, mul_one,
      ← mul_sum, ← mul_sum] at upper
    rw [div_le_iff₀ xp,add_mul,div_mul_cancel₀ _ xp.ne']
    linarith [Nat.floor_le xp.le, pair_upper pr xp]

end
end KiwiLean.R199.Crossing
