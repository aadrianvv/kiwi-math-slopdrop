import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A group average over a finite transitive action is the uniform average.
For W42.6 apply it to the images of one point and two different points
under a uniformly random permutation, then use exact overlap moments. -/
namespace KiwiLean.Wave42_6
open scoped BigOperators

theorem action_sum_const {G X R : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] [AddCommMonoid R]
    (f : X → R) (x y : X) :
    (∑ g : G, f (g • x)) = ∑ g : G, f (g • y) := by
  obtain ⟨h,hh⟩ := MulAction.exists_smul_eq G x y
  subst y
  exact (Equiv.sum_comp (Equiv.mulRight h) (fun g : G => f (g • x))).symm.trans (by
    change (∑ g : G, f ((g * h) • x)) = _
    simp only [mul_smul])

theorem action_average {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (f : X → ℝ) (x : X) :
    (∑ g : G, f (g • x)) / Fintype.card G = (∑ y : X, f y) / Fintype.card X := by
  have E : (Fintype.card X : ℝ) * (∑ g : G, f (g • x)) =
      (Fintype.card G : ℝ) * (∑ y : X, f y) := by
    calc
      _ = ∑ _y : X, ∑ g : G, f (g • x) := by simp
      _ = ∑ y : X, ∑ g : G, f (g • y) := by
        exact Finset.sum_congr rfl fun y _ => action_sum_const f x y
      _ = ∑ g : G, ∑ y : X, f (g • y) := Finset.sum_comm
      _ = ∑ _g : G, ∑ y : X, f y := by
        apply Finset.sum_congr rfl
        intro g _
        exact Equiv.sum_comp (MulAction.toPerm g) f
      _ = _ := by simp
  let : Nonempty X := ⟨x⟩
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hG hX).mpr
  simpa only [mul_comm] using E

/-- Each ordered distinct t-tuple has exactly the uniform law after a
uniform permutation, in the form needed for the overlap moments. -/
theorem permutation_embedding_average {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (f : (Fin t ↪ α) → ℝ) (e : Fin t ↪ α) :
    (∑ p : Equiv.Perm α, f (p • e)) / Fintype.card (Equiv.Perm α) =
      (∑ v : Fin t ↪ α, f v) / Fintype.card (Fin t ↪ α) := by
  let := Equiv.Perm.isMultiplyPretransitive α t
  exact action_average f e

/-- Minorant for the probability of exactly one overlap, without evaluating
the full hypergeometric probability. -/
theorem one_overlap_minorant (n : ℕ) :
    (n : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ≤ if n = 1 then 1 else 0 := by
  split_ifs with h
  · subst n
    norm_num
  · by_cases hz : n = 0
    · simp [hz]
    · have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
        (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)]

end KiwiLean.Wave42_6

#print axioms KiwiLean.Wave42_6.permutation_embedding_average
