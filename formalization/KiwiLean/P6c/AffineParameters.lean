import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Two admissible orders already force rational affine parameters. -/
namespace KiwiLean.P6c.Structure

theorem affine_parameters_rational {a b : ℝ} {n₁ n₂ m₁ m₂ : ℕ}
    (hne : n₁ ≠ n₂) (h₁ : (m₁:ℝ) = a*n₁+b) (h₂ : (m₂:ℝ) = a*n₂+b) :
    ∃ A B : ℚ, (A:ℝ) = a ∧ (B:ℝ) = b ∧
      ∀ n m : ℕ, (m:ℝ) = a*n+b ↔ (m:ℚ) = A*n+B := by
  let A : ℚ := ((m₂:ℚ)-m₁) / ((n₂:ℚ)-n₁)
  let B : ℚ := (m₁:ℚ) - A*n₁
  have hn : (n₂:ℝ) - n₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have ha : (A:ℝ) = a := by
    unfold A
    push_cast
    apply (div_eq_iff hn).mpr
    rw [h₂,h₁]
    ring
  have hb : (B:ℝ) = b := by
    unfold B
    push_cast
    rw [ha,h₁]
    ring
  refine ⟨A,B,ha,hb,?_⟩
  intro n m
  rw [← ha, ← hb]
  constructor <;> intro h <;> exact_mod_cast h

theorem infinite_admissible_rational {a b : ℝ}
    (h : Set.Infinite {n : ℕ | ∃ m : ℕ, (m:ℝ) = a*n+b}) :
    ∃ A B : ℚ, (A:ℝ) = a ∧ (B:ℝ) = b ∧
      ∀ n m : ℕ, (m:ℝ) = a*n+b ↔ (m:ℚ) = A*n+B := by
  obtain ⟨n₁,⟨m₁,h₁⟩,n₂,⟨m₂,h₂⟩,hne⟩ := h.nontrivial
  exact affine_parameters_rational hne h₁ h₂

#print axioms affine_parameters_rational
#print axioms infinite_admissible_rational
end KiwiLean.P6c.Structure
