module

public import KiwiLean.R400.ThetaLambdaTransforms
public import Mathlib.NumberTheory.Modular
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

@[expose] public section

/-!
# Six possible target changes and exact deck reduction for theta lambda

The checked S/T laws induce only six possible target changes, each
with an explicit short source representative. Undoing that target
change produces a genuine lambda-preserving modular transformation.
No covering or full deck-group identification is used.
-/

namespace KiwiLean.R400.LambdaFiniteSymmetries

open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups
open JacobiProduct ThetaLambdaLaw ThetaLambdaTransforms
noncomputable section

/-- Target changes in the order id, S, T, TS, ST, STS. -/
def targetSym (i : Fin 6) (z : ℂ) : ℂ :=
  (![z, 1 - z, z / (z - 1), (z - 1) / z, 1 / (1 - z), 1 / z] : Fin 6 → ℂ) i

def nextS (i : Fin 6) : Fin 6 := (![1, 0, 4, 5, 2, 3] : Fin 6 → Fin 6) i
def nextT (i : Fin 6) : Fin 6 := (![2, 3, 0, 1, 5, 4] : Fin 6 → Fin 6) i

theorem targetS (i : Fin 6) {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    1 - targetSym i z = targetSym (nextS i) z := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hn' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  fin_cases i <;> simp [targetSym, nextS] <;> field_simp [hz, hn, hn'] <;> ring

theorem targetT (i : Fin 6) {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    targetSym i z / (targetSym i z - 1) = targetSym (nextT i) z := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hn' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  fin_cases i <;> simp [targetSym, nextT] <;> field_simp [hz, hn, hn'] <;> ring

private theorem T_target_invol {z : ℂ} (h : z ≠ 1) :
    (z / (z - 1)) / ((z / (z - 1)) - 1) = z := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr h
  have eq : z / (z - 1) - 1 = 1 / (z - 1) := by field_simp [hn]; ring
  rw [eq]
  field_simp [hn]

/-- Injectivity of each target change on the punctured plane, without
assuming that all six values of a particular point are distinct. -/
theorem targetSym_injective (i : Fin 6) :
    Set.InjOn (targetSym i) {z | z ≠ 0 ∧ z ≠ 1} := by
  intro z hz w hw eq
  have hnz : z ≠ 0 := hz.1
  have hnw : w ≠ 0 := hw.1
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw.2
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.2)
  fin_cases i
  · simpa [targetSym] using eq
  · simp [targetSym] at eq
    exact eq
  · have cross := (div_eq_div_iff hz1 hw1).mp (by simpa [targetSym] using eq)
    linear_combination -cross
  · have cross := (div_eq_div_iff hnz hnw).mp (by simpa [targetSym] using eq)
    linear_combination cross
  · have ed : (1 : ℂ) / (1 - z) = 1 / (1 - w) := eq
    have cross := (div_eq_div_iff h1z h1w).mp ed
    linear_combination cross
  · have ed : (1 : ℂ) / z = 1 / w := eq
    have cross := (div_eq_div_iff hnz hnw).mp ed
    linear_combination -cross

def upperLambda (τ : ℍ) : ℂ := thetaLambda (τ : ℂ)

theorem upperLambda_punctures (τ : ℍ) : upperLambda τ ≠ 0 ∧ upperLambda τ ≠ 1 :=
  thetaLambdaData.avoids (τ : ℂ) τ.im_pos

theorem upperLambda_S (τ : ℍ) :
    upperLambda (ModularGroup.S • τ) = 1 - upperLambda τ := by
  rw [upperLambda, UpperHalfPlane.modular_S_smul]
  simpa [S, neg_div, one_div, inv_neg, upperLambda] using thetaLambda_S (τ := (τ : ℂ)) τ.im_pos

theorem upperLambda_T (τ : ℍ) :
    upperLambda (ModularGroup.T • τ) = upperLambda τ / (upperLambda τ - 1) := by
  rw [upperLambda, UpperHalfPlane.modular_T_smul]
  simpa [upperLambda, T, add_comm] using thetaLambda_T (τ := (τ : ℂ)) τ.im_pos

theorem upperLambda_Sinv (τ : ℍ) :
    upperLambda (ModularGroup.S⁻¹ • τ) = 1 - upperLambda τ := by
  have h := upperLambda_S (ModularGroup.S⁻¹ • τ)
  rw [smul_inv_smul] at h
  linear_combination h

theorem upperLambda_Tinv (τ : ℍ) :
    upperLambda (ModularGroup.T⁻¹ • τ) = upperLambda τ / (upperLambda τ - 1) := by
  have h := upperLambda_T (ModularGroup.T⁻¹ • τ)
  rw [smul_inv_smul] at h
  rw [h, T_target_invol (upperLambda_punctures (ModularGroup.T⁻¹ • τ)).2]

def representative (i : Fin 6) : SL(2, ℤ) :=
  (![1, ModularGroup.S, ModularGroup.T, ModularGroup.T * ModularGroup.S,
    ModularGroup.S * ModularGroup.T, ModularGroup.S * ModularGroup.T * ModularGroup.S] :
    Fin 6 → SL(2, ℤ)) i

theorem representative_acts (i : Fin 6) (τ : ℍ) :
    upperLambda (representative i • τ) = targetSym i (upperLambda τ) := by
  have nz := upperLambda_punctures τ
  fin_cases i
  · change upperLambda ((1 : SL(2, ℤ)) • τ) = upperLambda τ
    rw [one_smul]
  · exact upperLambda_S τ
  · exact upperLambda_T τ
  · change upperLambda ((ModularGroup.T * ModularGroup.S) • τ) =
      (upperLambda τ - 1) / upperLambda τ
    rw [mul_smul, upperLambda_T, upperLambda_S]
    field_simp [nz.1]
    ring
  · change upperLambda ((ModularGroup.S * ModularGroup.T) • τ) =
      1 / (1 - upperLambda τ)
    rw [mul_smul, upperLambda_S, upperLambda_T]
    field_simp [sub_ne_zero.mpr nz.2, sub_ne_zero.mpr (Ne.symm nz.2)]
    ring
  · change upperLambda ((ModularGroup.S * ModularGroup.T * ModularGroup.S) • τ) =
      1 / upperLambda τ
    rw [mul_smul, mul_smul, upperLambda_S, upperLambda_T, upperLambda_S]
    field_simp [nz.1]
    ring

/-- The label works simultaneously for every τ, rather than depending
on the point in the upper half-plane. -/
theorem exists_uniform_symmetry (γ : SL(2, ℤ)) :
    ∃ i : Fin 6, ∀ τ : ℍ, upperLambda (γ • τ) = targetSym i (upperLambda τ) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set (SL(2, ℤ))) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  induction hmem using Subgroup.closure_induction_left with
  | one =>
    exact ⟨0, fun τ => by simp [targetSym, one_smul]⟩
  | mul_left x hx y hy ih =>
    obtain ⟨i, hi⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | e
    · refine ⟨nextS i, fun τ => ?_⟩
      rw [mul_smul, upperLambda_S, hi]
      exact targetS i (upperLambda_punctures τ).1 (upperLambda_punctures τ).2
    · obtain rfl : x = ModularGroup.T := Set.mem_singleton_iff.mp e
      refine ⟨nextT i, fun τ => ?_⟩
      rw [mul_smul, upperLambda_T, hi]
      exact targetT i (upperLambda_punctures τ).1 (upperLambda_punctures τ).2
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, hi⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | e
    · refine ⟨nextS i, fun τ => ?_⟩
      rw [mul_smul, upperLambda_Sinv, hi]
      exact targetS i (upperLambda_punctures τ).1 (upperLambda_punctures τ).2
    · obtain rfl : x = ModularGroup.T := Set.mem_singleton_iff.mp e
      refine ⟨nextT i, fun τ => ?_⟩
      rw [mul_smul, upperLambda_Tinv, hi]
      exact targetT i (upperLambda_punctures τ).1 (upperLambda_punctures τ).2

/-- Undo the finite target change to get a source transformation that
preserves lambda identically. -/
theorem exists_deck_from_modular_reduction (γ : SL(2, ℤ)) :
    ∃ i : Fin 6, ∀ τ : ℍ,
      upperLambda ((representative i)⁻¹ • (γ • τ)) = upperLambda τ := by
  obtain ⟨i, hi⟩ := exists_uniform_symmetry γ
  refine ⟨i, fun τ => ?_⟩
  let w : ℍ := (representative i)⁻¹ • (γ • τ)
  have stepped : representative i • w = γ • τ := by
    unfold w
    rw [smul_inv_smul]
  have both := representative_acts i w
  rw [stepped, hi τ] at both
  exact targetSym_injective i (upperLambda_punctures w) (upperLambda_punctures τ) both.symm

end
end KiwiLean.R400.LambdaFiniteSymmetries
