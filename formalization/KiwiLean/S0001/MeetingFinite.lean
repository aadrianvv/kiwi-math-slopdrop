import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted collision observable in the independent product chain. -/
noncomputable def collisionWeight (p : ι → ℝ) (x y : ι) : ℝ :=
  if x = y then 1 / p x else 0

/-- Expectation of the collision observable for two independent initial states
    sampled from a distribution of strictly positive weights. -/
theorem stationary_collision_mean (p : ι → ℝ)
    (_hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    ∑ x, ∑ y, p x * p y * collisionWeight p x y = 1 := by
  have h : ∀ x, (∑ y, p x * p y * collisionWeight p x y) = p x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [collisionWeight]
    · intro y _ hne
      simp [collisionWeight, Ne.symm hne]
    · simp
  simp_rw [h]
  exact hs

/-- The two-time weighted collision correlation, calculated from the
    time-`t` transition probabilities of the independent product chain. -/
theorem stationary_collision_correlation (p : ι → ℝ) (P : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) :
    ∑ x, ∑ y, ∑ u, ∑ v,
      p x * p y * P x u * P y v * collisionWeight p x y * collisionWeight p u v =
      ∑ x, ∑ u, p x * (P x u)^2 / p u := by
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_eq_single u]
    · simp [collisionWeight]
      field_simp [ne_of_gt (hp x), ne_of_gt (hp u)]
    · intro v hv hne
      simp [collisionWeight, Ne.symm hne]
    · simp
  · intro y hy hne
    simp [collisionWeight, Ne.symm hne]
  · simp

noncomputable def totalVariation (p q : ι → ℝ) : ℝ :=
  (∑ i, |p i - q i|) / 2

/-- Total variation controls the expectation of any [0,1]-valued test,
    including a path-event probability conditional on the initial state. -/
theorem test_expectation_le_tv (p q f : ι → ℝ)
    (hpq : ∑ i, p i = ∑ i, q i)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    |(∑ i, p i * f i) - ∑ i, q i * f i| ≤ totalVariation p q := by
  have hz : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hpq, sub_self]
  have heq : 2 * ((∑ i, p i * f i) - ∑ i, q i * f i) =
      ∑ i, (p i - q i) * (2 * f i - 1) := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (p _) 2, mul_comm (q _) 2]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp [hpq]
  have hle : |∑ i, (p i - q i) * (2 * f i - 1)| ≤ ∑ i, |p i - q i| := by
    calc
      _ ≤ ∑ i, |(p i - q i) * (2 * f i - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        calc
          _ ≤ |p i - q i| * 1 := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hf0 i], by linarith [hf1 i]⟩) (abs_nonneg _)
          _ = _ := mul_one _
  rw [← heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
  unfold totalVariation
  linarith

/-- The total variation distance of product laws is at most the sum of the
    distances of the two marginals. -/
theorem product_tv_le (p q r s : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hr0 : ∀ i, 0 ≤ r i)
    (hq : ∑ i, q i = 1) (hr : ∑ i, r i = 1) :
    totalVariation (fun a : ι × ι => p a.1 * q a.2) (fun a => r a.1 * s a.2) ≤
      totalVariation p r + totalVariation q s := by
  unfold totalVariation
  rw [Fintype.sum_prod_type]
  have hp : ∀ i j, |p i * q j - r i * s j| ≤
      |p i - r i| * q j + r i * |q j - s j| := by
    intro i j
    have heq : p i * q j - r i * s j = (p i - r i) * q j + r i * (q j - s j) := by ring
    rw [heq]
    calc
      _ ≤ |(p i - r i) * q j| + |r i * (q j - s j)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hq0 j), abs_of_nonneg (hr0 i)]
  have hh : ∑ i, ∑ j, |p i * q j - r i * s j| ≤
      ∑ i, ∑ j, (|p i - r i| * q j + r i * |q j - s j|) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq, mul_one] at hh
  rw [← Finset.sum_mul, hr, one_mul] at hh
  dsimp
  linarith

/-- Uniform block success gives a uniform expectation bound from the actual
    killed transition kernel at the block endpoint. `m` is the vector of mean
    meeting times. The inequality is the first-step bound, since time spent in
    a block before meeting is at most `T`. -/
theorem block_mean_bound (K : ι → ι → ℝ) (m : ι → ℝ) (T : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, ∑ j, K i j ≤ 3 / 4)
    (hrec : ∀ i, m i ≤ T + ∑ j, K i j * m j) :
    ∀ i, m i ≤ 4 * T := by
  intro i
  obtain ⟨a, ha, ham⟩ := Finset.exists_max_image (Finset.univ : Finset ι) m ⟨i, Finset.mem_univ _⟩
  have hmmax : ∀ j, m j ≤ m a := fun j => ham j (Finset.mem_univ j)
  have hh : ∑ j, K a j * m j ≤ (3 / 4 : ℝ) * m a := calc
    _ ≤ ∑ j, K a j * m a := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmmax _) (hK _ _)
    _ = (∑ j, K a j) * m a := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs _) (hm _)
  have ha' := hrec a
  linarith [hmmax i]

end KiwiLean.S0001
