module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.R200

noncomputable def uniformAvg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

theorem uniformAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAvg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformAvg, h]

theorem uniformAvg_nonneg {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ uniformAvg f := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun a _ => hf a
  · positivity

theorem uniformAvg_mono {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : uniformAvg f ≤ uniformAvg g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun a _ => h a

theorem uniformAvg_congr {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ}
    (h : ∀ a, f a = g a) : uniformAvg f = uniformAvg g := by
  unfold uniformAvg
  simp_rw [h]

theorem uniformAvg_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (f : β → ℝ) :
    uniformAvg (fun a => f (e a)) = uniformAvg f := by
  unfold uniformAvg
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

theorem uniformAvg_product {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) :
    uniformAvg (fun x : α × β => f x.1 * g x.2) = uniformAvg f * uniformAvg g := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uniformAvg
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Fintype.card_prod]
  push_cast
  field_simp

theorem uniformAvg_product_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → β → ℝ) :
    uniformAvg (fun x : α × β => f x.1 x.2) =
      uniformAvg (fun a => uniformAvg (fun b => f a b)) := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uniformAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [div_eq_mul_inv]
  push_cast
  simp_rw [← Finset.sum_mul]
  field_simp

theorem uniformAvg_const_mul {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (f : α → ℝ) :
    uniformAvg (fun a => c * f a) = c * uniformAvg f := by
  unfold uniformAvg
  rw [← Finset.mul_sum]
  ring

theorem uniformAvg_ite_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq α] (a : α) (f : β → ℝ) (c : ℝ) :
    uniformAvg (fun x : α × β => if x.1 = a then f x.2 else c) =
      (1 / (Fintype.card α : ℝ)) * uniformAvg f +
        (1 - 1 / (Fintype.card α : ℝ)) * c := by
  classical
  have hA : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ i : α, ∑ x : β, if i = a then f x else c) =
      (∑ x, f x) + ((Fintype.card α - 1 : ℕ) : ℝ) * (Fintype.card β : ℝ) * c := by
    simp_rw [Finset.sum_ite_irrel]
    rw [Finset.sum_ite]
    simp [Finset.filter_eq', Finset.filter_ne', Finset.sum_const, nsmul_eq_mul]
    ring
  unfold uniformAvg
  rw [Fintype.sum_prod_type, hsum, Fintype.card_prod]
  push_cast
  have hcard : 1 ≤ Fintype.card α := Fintype.card_pos
  rw [Nat.cast_sub hcard]
  push_cast
  field_simp

theorem exp_neg_half_le_two_thirds : Real.exp (-(1 : ℝ) / 2) ≤ 2 / 3 := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.exp_neg]
  have h : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hi := one_div_le_one_div_of_le (show (0 : ℝ) < 3 / 2 by norm_num) h
  norm_num at hi ⊢
  exact hi

theorem exp_neg_half_nat (n : ℕ) :
    Real.exp (-(n : ℝ) / 2) = (Real.exp (-(1 : ℝ) / 2)) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem exp_neg_half_le_geometric (n : ℕ) :
    Real.exp (-(n : ℝ) / 2) ≤ (2 / 3 : ℝ) ^ n := by
  rw [exp_neg_half_nat]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_half_le_two_thirds n

theorem tsum_two_thirds_succ : (∑' n : ℕ, (2 / 3 : ℝ) ^ (n + 1)) ≤ 3 := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_exp_neg_half_tail_le_three (H p : ℕ) :
    (∑ h ∈ Finset.Ico H p, Real.exp (-((h + 1 : ℕ) : ℝ) / 2)) ≤ 3 := by
  have hs : Summable (fun n : ℕ => (2 / 3 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_right
        (2 / 3 : ℝ)
  calc
    (∑ h ∈ Finset.Ico H p, Real.exp (-((h + 1 : ℕ) : ℝ) / 2)) ≤
        ∑ h ∈ Finset.Ico H p, (2 / 3 : ℝ) ^ (h + 1) := by
      apply Finset.sum_le_sum
      intro h _
      exact exp_neg_half_le_geometric (h + 1)
    _ ≤ ∑' n : ℕ, (2 / 3 : ℝ) ^ (n + 1) :=
      hs.sum_le_tsum _ fun _ _ => by positivity
    _ ≤ 3 := tsum_two_thirds_succ

end KiwiLean.R200
