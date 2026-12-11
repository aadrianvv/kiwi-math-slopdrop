import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Meromorphic.Basic

namespace KiwiLean.Wave5_6.Continuation

open Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def smallMatrix {n : ℕ} (J : (Fin n → ℂ) →L[ℂ] E)
    (P : E →L[ℂ] (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' (1 - P.toLinearMap.comp J.toLinearMap)

/-- Adjugate form of the finite-rank correction. It is an identity
even at zeros of the finite-dimensional determinant. -/
theorem finite_rank_correction {n : ℕ} (J : (Fin n → ℂ) →L[ℂ] E)
    (P : E →L[ℂ] (Fin n → ℂ)) (b : E) :
    let M := smallMatrix J P
    let a := M.adjugate *ᵥ P b
    let y := M.det • b + J a
    y - J (P y) = M.det • b := by
  dsimp only
  let M := smallMatrix J P
  let a := M.adjugate *ᵥ P b
  have ha : a - P (J a) = M.det • P b := by
    calc a - P (J a) = M *ᵥ a := by
           change _ = (LinearMap.toMatrix' (1 - P.toLinearMap.comp J.toLinearMap)) *ᵥ a
           rw [LinearMap.toMatrix'_mulVec]
           rfl
         _ = M.det • P b := by
           dsimp only [a]
           rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  change M.det • b + J a - J (P (M.det • b + J a)) = M.det • b
  rw [P.map_add,P.map_smul,J.map_add,J.map_smul]
  have h := congrArg J ha
  rw [J.map_sub,J.map_smul] at h
  rw [← h]
  abel

theorem finite_rank_scaled_solve {n : ℕ} (A B : E →L[ℂ] E)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (b : E)
    (hB : ∀ x, A (B x) = x)
    (J : (Fin n → ℂ) →L[ℂ] E) (hJ : J = B.comp U) :
    let M := smallMatrix J P
    let a := M.adjugate *ᵥ P (B b)
    let y := M.det • (B b) + J a
    A y - U (P y) = M.det • b := by
  have h := congrArg A (finite_rank_correction J P (B b))
  simp only [A.map_smul,A.map_sub,hB] at h
  simpa only [hJ,ContinuousLinearMap.comp_apply,hB] using h

#print axioms finite_rank_scaled_solve
end KiwiLean.Wave5_6.Continuation
