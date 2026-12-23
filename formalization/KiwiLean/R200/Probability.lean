import KiwiLean.R200.LowerBound
import Mathlib.Analysis.MeanInequalities

namespace KiwiLean.R200

open KiwiLean.R209

structure FinLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  sum_eq_one : ∑ a, weight a = 1

noncomputable def expectation {α : Type*} [Fintype α] (μ : FinLaw α) (f : α → ℝ) : ℝ :=
  ∑ a, μ.weight a * f a

noncomputable def pairExpectation {α : Type*} [Fintype α] (μ : FinLaw α) (f : α → α → ℝ) : ℝ :=
  ∑ a, ∑ b, μ.weight a * μ.weight b * f a b

noncomputable def tripleExpectation {α : Type*} [Fintype α] (μ : FinLaw α)
    (f : α → α → α → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, μ.weight a * μ.weight b * μ.weight c * f a b c

theorem expectation_mono {α : Type*} [Fintype α] (μ : FinLaw α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : expectation μ f ≤ expectation μ g := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)

theorem pairExpectation_mono {α : Type*} [Fintype α] (μ : FinLaw α) {f g : α → α → ℝ}
    (h : ∀ a b, f a b ≤ g a b) : pairExpectation μ f ≤ pairExpectation μ g := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (μ.nonneg a) (μ.nonneg b))

theorem tripleExpectation_mono {α : Type*} [Fintype α] (μ : FinLaw α)
    {f g : α → α → α → ℝ} (h : ∀ a b c, f a b c ≤ g a b c) :
    tripleExpectation μ f ≤ tripleExpectation μ g := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left (h a b c)
    (mul_nonneg (mul_nonneg (μ.nonneg a) (μ.nonneg b)) (μ.nonneg c))

theorem pairExpectation_const {α : Type*} [Fintype α] (μ : FinLaw α) (c : ℝ) :
    pairExpectation μ (fun _ _ => c) = c := by
  unfold pairExpectation
  simp_rw [← Finset.sum_mul]
  simp [← Finset.mul_sum, μ.sum_eq_one]

theorem pairExpectation_nonneg {α : Type*} [Fintype α] (μ : FinLaw α) {f : α → α → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) : 0 ≤ pairExpectation μ f := by
  unfold pairExpectation
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg (mul_nonneg (μ.nonneg a) (μ.nonneg b)) (hf a b)

theorem tripleExpectation_const {α : Type*} [Fintype α] (μ : FinLaw α) (c : ℝ) :
    tripleExpectation μ (fun _ _ _ => c) = c := by
  unfold tripleExpectation
  simp_rw [← Finset.sum_mul]
  simp [← Finset.mul_sum, μ.sum_eq_one]

theorem tripleExpectation_fst {α : Type*} [Fintype α] (μ : FinLaw α) (f : α → α → ℝ) :
    tripleExpectation μ (fun a b _ => f a b) = pairExpectation μ f := by
  unfold tripleExpectation pairExpectation
  simp_rw [show ∀ a b c, μ.weight a * μ.weight b * μ.weight c * f a b =
    (μ.weight a * μ.weight b * f a b) * μ.weight c by intros; ring]
  simp_rw [← Finset.mul_sum]
  simp only [μ.sum_eq_one, mul_one]

theorem tripleExpectation_second {α : Type*} [Fintype α] (μ : FinLaw α) (f : α → α → ℝ) :
    tripleExpectation μ (fun a _ c => f a c) = pairExpectation μ f := by
  unfold tripleExpectation pairExpectation
  calc
    (∑ a, ∑ b, ∑ c, μ.weight a * μ.weight b * μ.weight c * f a c) =
        ∑ a, ∑ c, ∑ b, μ.weight a * μ.weight b * μ.weight c * f a c := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ c, (μ.weight a * μ.weight c * f a c) * (∑ b, μ.weight b) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ c, μ.weight a * μ.weight c * f a c := by simp [μ.sum_eq_one]

theorem tripleExpectation_third {α : Type*} [Fintype α] (μ : FinLaw α) (f : α → α → ℝ) :
    tripleExpectation μ (fun _ b c => f b c) = pairExpectation μ f := by
  unfold tripleExpectation pairExpectation
  calc
    (∑ a, ∑ b, ∑ c, μ.weight a * μ.weight b * μ.weight c * f b c) =
        ∑ b, ∑ a, ∑ c, μ.weight a * μ.weight b * μ.weight c * f b c := by
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ a, μ.weight a * μ.weight b * μ.weight c * f b c := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, (μ.weight b * μ.weight c * f b c) * (∑ a, μ.weight a) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ b, ∑ c, μ.weight b * μ.weight c * f b c := by simp [μ.sum_eq_one]

theorem tripleExpectation_add {α : Type*} [Fintype α] (μ : FinLaw α)
    (f g : α → α → α → ℝ) :
    tripleExpectation μ (fun a b c => f a b c + g a b c) =
      tripleExpectation μ f + tripleExpectation μ g := by
  unfold tripleExpectation
  simp only [mul_add, Finset.sum_add_distrib]

theorem tripleExpectation_div {α : Type*} [Fintype α] (μ : FinLaw α)
    (f : α → α → α → ℝ) (d : ℝ) :
    tripleExpectation μ (fun a b c => f a b c / d) = tripleExpectation μ f / d := by
  unfold tripleExpectation
  simp only [div_eq_mul_inv]
  simp_rw [show ∀ a b c, μ.weight a * μ.weight b * μ.weight c * (f a b c * d⁻¹) =
    (μ.weight a * μ.weight b * μ.weight c * f a b c) * d⁻¹ by intros; ring]
  simp_rw [← Finset.sum_mul]

theorem tripleExpectation_pair_average {α : Type*} [Fintype α] (μ : FinLaw α)
    (f : α → α → ℝ) :
    tripleExpectation μ (fun a b c => (f a b + f a c + f b c) / 3) = pairExpectation μ f := by
  rw [show (fun a b c => (f a b + f a c + f b c) / 3) =
    (fun a b c => f a b / 3 + f a c / 3 + f b c / 3) by funext a b c; ring]
  rw [tripleExpectation_add, tripleExpectation_add]
  rw [tripleExpectation_div, tripleExpectation_div, tripleExpectation_div]
  rw [tripleExpectation_fst, tripleExpectation_second, tripleExpectation_third]
  ring

theorem cubeRoot_le_average {p x y z : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hprod : p ≤ x * y * z) :
    p ^ (1 / 3 : ℝ) ≤ (x + y + z) / 3 := by
  have hroot : p ^ (1 / 3 : ℝ) ≤ (x * y * z) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hp hprod (by norm_num)
  have hmul : (x * y * z) ^ (1 / 3 : ℝ) =
      x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]
  rw [hmul] at hroot
  have hAM := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
    (p₁ := x) (p₂ := y) (p₃ := z) (by norm_num) (by norm_num) (by norm_num)
    hx hy hz (by norm_num)
  calc
    p ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ) := hroot
    _ ≤ (x + y + z) / 3 := by
      convert hAM using 1
      ring

theorem cubeRoot_card_le_pairExpectation {p : ℕ} (μ : FinLaw (Order p)) :
    (p : ℝ) ^ (1 / 3 : ℝ) ≤
      pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) := by
  let f : Order p → Order p → ℝ := fun a b => (commonOrderLength a b : ℝ)
  have hpoint : ∀ a b c, (p : ℝ) ^ (1 / 3 : ℝ) ≤ (f a b + f a c + f b c) / 3 := by
    intro a b c
    apply cubeRoot_le_average (by positivity) (by positivity) (by positivity) (by positivity)
    simpa only [f, Nat.cast_mul] using
      (Nat.cast_le (α := ℝ)).mpr (card_le_commonOrderLength_product a b c)
  have h := tripleExpectation_mono μ hpoint
  rw [tripleExpectation_const, tripleExpectation_pair_average] at h
  exact h

end KiwiLean.R200
