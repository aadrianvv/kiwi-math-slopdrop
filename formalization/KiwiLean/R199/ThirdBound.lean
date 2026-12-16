import KiwiLean.R199.DivisorTriples

/-!
# Uniform third inclusion-exclusion bound

The primes lie above a fixed threshold chosen after the permitted
error. Every nonempty residual row then has enough room for the
prime-counting estimate, while marked prime squares have small
total reciprocal mass.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter
noncomputable section

theorem few_real {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ((Nat.primesLE ⌊X⌋₊).card:ℝ) ≤ δ*X := by
  obtain ⟨M, few⟩ := eventually_atTop.mp (eventually_few_primes dp)
  filter_upwards [eventually_ge_atTop (M:ℝ)] with X big
  exact (few _ (Nat.le_floor big)).trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le ((Nat.cast_nonneg _).trans big)) dp.le)

private theorem pair_lower {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    {X : ℝ} (xp : 0 < X) {δ R : ℝ} (dp : 0 < δ)
    (few : ∀ x ≥ R, ((Nat.primesLE ⌊x⌋₊).card:ℝ) ≤ δ*x)
    (above : ∀ p ∈ P, R ≤ p) :
    X * I₂ P X / 4 - X * δ * mass P ≤ ∑ n ∈ segment ⌊X⌋₊, pairWeight P n := by
  rw [pair_floor, I₂, ← mul_assoc, mul_comm X, mul_assoc, mul_div_cancel_left₀ _ (by norm_num),
    mul_sum,mass,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have pp : (0:ℝ) < p := by exact_mod_cast (pr p hp).pos
  have cost : X*δ*(p:ℝ)⁻¹ = δ*(X/p) := by rw [div_eq_mul_inv]; ring
  rw [← mul_assoc, ← div_eq_mul_inv,cost]
  by_cases large : R ≤ X / p
  · exact (sub_le_sub_left (few _ large) _).trans (floor_bounds pr (div_pos xp pp)).1
  have empty : initial P (X/p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    exact large ((above _ (mem_filter.mp hq).1).trans (mem_filter.mp hq).2)
  rw [← floor_initial pr, empty, mass, floorSum, sum_empty, sum_empty, mul_zero]
  exact sub_nonpos.mpr (by positivity)

private theorem square_upper {P : Finset ℕ} {X : ℝ} (xp : 0 < X)
    {δ : ℝ} (small : ∀ p ∈ P, (p:ℝ)⁻¹ ≤ δ) :
    ∑ n ∈ segment ⌊X⌋₊, squareWeight P n ≤ X * δ * mass P := by
  unfold squareWeight
  rw [sum_comm,mass,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [sum_boole]
  change ((multiples (segment ⌊X⌋₊) (p*p)).card : ℝ) ≤ _
  rw [multiples_card,Nat.cast_mul]
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [div_eq_mul_inv,mul_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (small p hp) xp.le) (by positivity)

theorem triple_upper {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {X : ℝ} (xp : 0 < X) :
    ∑ n ∈ segment ⌊X⌋₊, tripleWeight P n ≤ X * I₃ P X / 8 := by
  unfold tripleWeight
  rw [sum_comm, I₃, mul_left_comm, show ∀ z : ℝ, 2*z/8 = z/4 by intro z; ring, mul_sum,
    Finset.sum_div]
  apply sum_le_sum
  intro p hp
  have pp : (0:ℝ) < p := by exact_mod_cast (pr p hp).pos
  rw [← mul_assoc, ← div_eq_mul_inv]
  apply le_trans _ (pair_upper pr (div_pos xp pp))
  rw [pair_floor,sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_boole]
  change ((multiples (segment ⌊X⌋₊) (p*(q*r))).card : ℝ) = _
  rw [multiples_card,Nat.cast_mul,Nat.cast_mul,div_div,div_div]

theorem third {ε : ℝ} (ep : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, R ≤ p) →
      mass P ≤ 1 → ∀ X ≥ R, 1 - I₁ P X + I₂ P X/2 - I₃ P X/6 - ε ≤ (Sign.mark P).avg X := by
  let δ := ε/5
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨M, few⟩ := eventually_atTop.mp (few_real dp)
  let R := max 1 (max M (1/δ))
  have one : 1 ≤ R := le_max_left _ _
  have small : 1/δ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have cut : M ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R,one,?_⟩
  intro P pr above m X big
  have xp := zero_lt_one.trans_le (one.trans big)
  have cost : 1 ≤ X*δ := (div_le_iff₀ dp).mp (small.trans big)
  have sq := square_upper xp (P := P) (δ := δ) fun p hp => by
    have pp : 0 < (p:ℝ) := by exact_mod_cast (pr p hp).pos
    rw [← one_div,div_le_iff₀ pp,mul_comm]
    exact (div_le_iff₀ dp).mp (small.trans (above p hp))
  have pair := pair_lower pr xp dp (fun x hx => few x (cut.trans hx)) above
  have lo := sum_le_sum (s := segment ⌊X⌋₊) (fun n hn =>
    triple_point_lower pr (mem_Icc.mp hn).1)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_segment,mul_one,
    ← mul_sum] at lo
  have hi := (floor_bounds pr xp).2
  rw [← weight_floor] at hi
  rw [Sign.avg,le_div_iff₀ xp]
  unfold I₁
  have h : X*δ*mass P ≤ X*δ := mul_le_of_le_one_right (by positivity) m
  have eq : ε = 5*δ := by unfold δ; ring
  linarith only [lo, hi, pair, sq, triple_upper pr xp, Nat.lt_floor_add_one X, cost, h,
    congrArg (fun z => z*X) eq]

end
end KiwiLean.R199.Crossing
