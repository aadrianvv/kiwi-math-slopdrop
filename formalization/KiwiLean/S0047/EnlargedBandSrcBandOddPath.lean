import OAI.RepresentationTheory.Saxl.BandMatrices
import OAI.RepresentationTheory.Saxl.BandPairing
import OAI.RepresentationTheory.Saxl.Model

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Band/OddPath.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Band/OddPath.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Odd Path. -/

section

noncomputable section
namespace Saxl.Band

def basisCoordinates : Mat →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun X := ![(X 0 0 + X 1 1)/2, (X 0 0 - X 1 1)/2,
    (X 0 1 + X 1 0)/2, (X 0 1 - X 1 0)/2]
  map_add' X Y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c X := by
    ext i
    fin_cases i <;> simp <;> ring

def matrixBasisEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] Mat where
  toFun c := ∑ i : Fin 4, c i • basis i.val
  invFun := basisCoordinates
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c d := by simp [smul_smul, Finset.smul_sum]
  left_inv c := by
    ext i
    fin_cases i <;>
      simp [basisCoordinates, Fin.sum_univ_succ, basis] <;> ring
  right_inv X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basisCoordinates, Fin.sum_univ_succ, basis] <;> ring

def conjugationEquiv : Mat ≃ₗ[ℂ] Mat where
  toLinearMap := conjugation
  invFun X := Qinv * X * Q
  left_inv X := by
    change Qinv * (Q * X * Qinv) * Q = X
    simp only [mul_assoc, Qinv_mul_Q, mul_one]
    rw [← mul_assoc Qinv Q X, Qinv_mul_Q, one_mul]
  right_inv X := by
    change Q * (Qinv * X * Q) * Qinv = X
    simp only [mul_assoc, Q_mul_Qinv, mul_one]
    rw [← mul_assoc Q Qinv X, Q_mul_Qinv, one_mul]

def pathBasis : Module.Basis (Fin 4) ℂ Mat :=
  (Pi.basisFun ℂ (Fin 4)).map (matrixBasisEquiv.trans conjugationEquiv)

lemma pathBasis_apply (i : Fin 4) : pathBasis i = conjugation (basis i.val) := by
  simp [pathBasis, matrixBasisEquiv, Pi.basisFun_apply,
    Pi.single_apply, conjugationEquiv]

end Saxl.Band

namespace Saxl.Columns

end Saxl.Columns
end
end

end OAI
