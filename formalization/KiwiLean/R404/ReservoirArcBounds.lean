import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplying the near-zero gap and retaining one integrable far factor -/

noncomputable section
set_option autoImplicit false
open Finset
open scoped BigOperators

namespace KiwiLean.R404

theorem norm_product_of_quadratic_gap {ι : Type*} (I : Finset ι) (f : ι → ℂ)
    {c x : ℝ} (h : ∀ i ∈ I, ‖f i‖ ≤ 1 - c*x^2) :
    ‖∏ i ∈ I, f i‖ ≤ Real.exp (-c*(I.card:ℝ)*x^2) := by
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ _i ∈ I, Real.exp (-c*x^2) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi =>
        (h i hi).trans (by
          rw [show -c*x^2 = -(c*x^2) by ring]
          linarith only [Real.add_one_le_exp (-(c*x^2))]))
    _ = _ := by
      rw [prod_const, ← Real.exp_nat_mul]
      congr 1
      ring

theorem norm_product_of_one_retained_factor {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (a : ι) (ha : a ∈ I) (f : ι → ℂ) {q B : ℝ}
    (hAnchor : ‖f a‖ ≤ B) (hOther : ∀ i ∈ I, i ≠ a → ‖f i‖ ≤ q) :
    ‖∏ i ∈ I, f i‖ ≤ B * q^(I.card-1) := by
  rw [Complex.norm_prod, ← prod_erase_mul _ _ ha]
  have hTail : (∏ i ∈ I.erase a, ‖f i‖) ≤ q^(I.card-1) := by
    calc
      _ ≤ ∏ _i ∈ I.erase a, q := prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i hi => hOther i (mem_of_mem_erase hi) (ne_of_mem_erase hi))
      _ = _ := by rw [prod_const, card_erase_of_mem ha]
  rw [mul_comm B]
  exact mul_le_mul hTail hAnchor (norm_nonneg _) ((prod_nonneg fun _ _ => norm_nonneg _).trans hTail)

#print axioms norm_product_of_quadratic_gap
#print axioms norm_product_of_one_retained_factor

end KiwiLean.R404
