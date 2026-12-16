import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-! # A finite coupling bound for a bounded complex observable

This isolates the quantitative transfer from partner disagreement to continuity.
It does not supply a coupling or prove a bound on the disagreement event.
-/

set_option autoImplicit false

open scoped BigOperators
noncomputable section

namespace KiwiLean.R398

/-- Uniform mean of a complex observable, defined to be zero on an empty type. -/
def uniformObservable {A : Type*} [Fintype A] (f : A → ℂ) : ℂ :=
  (∑ a, f a) / (Fintype.card A : ℂ)

theorem norm_uniformObservable_sub_le {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : A → ℂ) (g : B → ℂ) (bad : Finset A)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1)
    (hgood : ∀ a, a ∉ bad → f a = g (e a)) :
    ‖uniformObservable f - uniformObservable g‖ ≤
      2 * (bad.card : ℝ) / (Fintype.card A : ℝ) := by
  classical
  have he : (∑ a : A, g (e a)) = ∑ b : B, g b :=
    Fintype.sum_equiv e (fun a => g (e a)) g (fun _ => rfl)
  unfold uniformObservable
  rw [← Fintype.card_congr e, ← he, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_natCast]
  have hs : (∑ a : A, (f a - g (e a))) = ∑ a ∈ bad, (f a - g (e a)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro a _ ha
    rw [hgood a ha, sub_self]
  rw [hs]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    ‖∑ a ∈ bad, (f a - g (e a))‖ ≤ ∑ a ∈ bad, ‖f a - g (e a)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ bad, (2:ℝ) := Finset.sum_le_sum fun a _ => by
      exact (norm_sub_le _ _).trans (by simpa only [one_add_one_eq_two] using add_le_add (hf a) (hg (e a)))
    _ = _ := by simp [mul_comm]

theorem norm_uniformObservable_sub_of_labels {A B C : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (u : A → C) (v : B → C) (weight : C → ℂ)
    [DecidableEq C] (hw : ∀ c, ‖weight c‖ ≤ 1) :
    ‖uniformObservable (fun a => weight (u a)) -
      uniformObservable (fun b => weight (v b))‖ ≤
        2 * ((Finset.univ.filter fun a => u a ≠ v (e a)).card : ℝ) /
          (Fintype.card A : ℝ) := by
  classical
  refine norm_uniformObservable_sub_le e _ _ _ (fun a => hw _) (fun b => hw _) ?_
  intro a ha
  have h : u a = v (e a) := by simpa using ha
  exact congrArg weight h

/-- An injective encoding of the exceptional configurations into an interface
event bounds the difference of the original observable means. The encoding
needs to be defined only on exceptional configurations. -/
theorem norm_uniformObservable_sub_le_of_encode {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B) (f : A → ℂ) (g : B → ℂ) (bad : Finset A) (hit : Finset C)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1)
    (hgood : ∀ a, a ∉ bad → f a = g (e a))
    (hAC : Fintype.card A = Fintype.card C)
    (encode : (↑bad : Set A) → (↑hit : Set C)) (hencode : Function.Injective encode) :
    ‖uniformObservable f - uniformObservable g‖ ≤
      2 * (hit.card : ℝ) / (Fintype.card C : ℝ) := by
  classical
  have hc : bad.card ≤ hit.card := by
    have h : Fintype.card ↥bad ≤ Fintype.card ↥hit :=
      Fintype.card_le_of_injective encode hencode
    simpa only [Fintype.card_coe] using h
  apply (norm_uniformObservable_sub_le e f g bad hf hg hgood).trans
  rw [hAC]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) zero_le_two

#print axioms norm_uniformObservable_sub_le
#print axioms norm_uniformObservable_sub_of_labels
#print axioms norm_uniformObservable_sub_le_of_encode

end KiwiLean.R398
