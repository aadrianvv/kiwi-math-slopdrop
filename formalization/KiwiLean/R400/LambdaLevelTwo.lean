import KiwiLean.R400.GammaTwoGeneration
import KiwiLean.R400.ThetaLambdaCovering

/-!
# R400: the six analytic λ symmetries and the actual level-two residue

The same S/T transition table governs both the analytic target
symmetries and reduction of integer matrices modulo two. Remove
the matching representative, and the remainder is in Mathlib's
actual Γ(2), hence a genuine lambda-invariant marked word action.
-/

set_option autoImplicit false

namespace KiwiLean.R400.LambdaLevelTwo

open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups
open LambdaFiniteSymmetries LambdaCompactReduction LambdaWordMonodromy

/-- Actual reduction of unimodular matrices modulo two. -/
def reduction : SL(2, ℤ) →* SL(2, ZMod 2) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

private theorem reduction_nextS (i : Fin 6) :
    reduction (representative (nextS i)) = reduction ModularGroup.S * reduction (representative i) := by
  fin_cases i <;> decide

private theorem reduction_nextT (i : Fin 6) :
    reduction (representative (nextT i)) = reduction ModularGroup.T * reduction (representative i) := by
  fin_cases i <;> decide

private theorem reduction_S_inv : reduction ModularGroup.S⁻¹ = reduction ModularGroup.S := by
  decide

private theorem reduction_T_inv : reduction ModularGroup.T⁻¹ = reduction ModularGroup.T := by
  decide

/-- The six displayed representatives exhaust the actual mod-two
reductions of integral Möbius transformations. -/
theorem exists_representative_same_reduction (g : SL(2, ℤ)) :
    ∃ i : Fin 6, reduction g = reduction (representative i) := by
  have closureMem : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set (SL(2, ℤ))) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  induction closureMem using Subgroup.closure_induction_left with
  | one => exact ⟨0, rfl⟩
  | mul_left x hx y hy ih =>
    obtain ⟨i, same⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | hT
    · exact ⟨nextS i, by rw [map_mul, same, reduction_nextS]⟩
    · obtain rfl : x = ModularGroup.T := Set.mem_singleton_iff.mp hT
      exact ⟨nextT i, by rw [map_mul, same, reduction_nextT]⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, same⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | hT
    · exact ⟨nextS i, by rw [map_mul, reduction_S_inv, same, reduction_nextS]⟩
    · obtain rfl : x = ModularGroup.T := Set.mem_singleton_iff.mp hT
      exact ⟨nextT i, by rw [map_mul, reduction_T_inv, same, reduction_nextT]⟩

theorem gammaTwo_left_remainder {g : SL(2, ℤ)} {i : Fin 6}
    (same : reduction g = reduction (representative i)) :
    (representative i)⁻¹ * g ∈ CongruenceSubgroup.Gamma 2 := by
  change reduction ((representative i)⁻¹ * g) = 1
  rw [map_mul, map_inv, same, inv_mul_cancel]

theorem gammaTwo_right_remainder {g : SL(2, ℤ)} {i : Fin 6}
    (same : reduction g = reduction (representative i)) :
    g * (representative i)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := by
  change reduction (g * (representative i)⁻¹) = 1
  rw [map_mul, map_inv, same, mul_inv_cancel]

/-- The actual theta ratio, including its target puncture proof, is
invariant under every element of level two. -/
theorem lambdaMap_gammaTwo_invariant (g : SL(2, ℤ))
    (levelTwo : g ∈ CongruenceSubgroup.Gamma 2) (τ : ℍ) :
    lambdaMap (g • τ) = lambdaMap τ := by
  obtain ⟨word, sameAction⟩ := gammaTwo_has_marked_word_action g levelTwo
  rw [← sameAction τ]
  exact lambda_wordSL word τ

/-- The analytic label may be chosen to match actual integer
reduction; it is not merely an uncorrelated finite label. -/
theorem exists_levelTwo_analytic_label (g : SL(2, ℤ)) :
    ∃ i : Fin 6, reduction g = reduction (representative i) ∧
      ∀ τ : ℍ, upperLambda (g • τ) = targetSym i (upperLambda τ) := by
  obtain ⟨i, same⟩ := exists_representative_same_reduction g
  let h : SL(2, ℤ) := (representative i)⁻¹ * g
  have levelTwo : h ∈ CongruenceSubgroup.Gamma 2 := gammaTwo_left_remainder same
  refine ⟨i, same, fun τ => ?_⟩
  have factored : representative i • (h • τ) = g • τ := by
    unfold h
    rw [mul_smul, smul_inv_smul]
  have invariance : upperLambda (h • τ) = upperLambda τ :=
    congrArg Subtype.val (lambdaMap_gammaTwo_invariant h levelTwo τ)
  rw [← factored, representative_acts, invariance]

end KiwiLean.R400.LambdaLevelTwo
