module

public import KiwiLean.R402.TransverseSubstitution

@[expose] public section

/-!
# Binary pure powers detect every homogeneous linear functional

A genuine degree-n functional is determined by testing all powers of
linear forms. We reuse the checked R401 polarization lemma rather than
assuming a generic evaluation matrix or silently restricting the field.
-/

namespace KiwiLean.R402.BinaryPowerEvaluation

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R401.PencilNormalization
open R402.TransverseSubstitution

noncomputable section

variable (K : Type*) [Field K]

private def binaryLinearMap : (Fin 2 → K) →ₗ[K] MvPolynomial (Fin 2) K :=
  (Pi.basisFun K (Fin 2)).constr K X

private theorem binaryLinearMap_apply (ξ : Fin 2 → K) :
    binaryLinearMap K ξ = binaryLinear ξ := by
  have expand : (∑ i : Fin 2, ξ i • Pi.basisFun K (Fin 2) i) = ξ :=
    (Pi.basisFun K (Fin 2)).sum_equivFun ξ
  conv_lhs => rw [← expand]
  rw [map_sum]
  simp only [map_smul,binaryLinearMap,Basis.constr_basis]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,binaryLinear]

theorem binaryLinear_onto {p : MvPolynomial (Fin 2) K} (pGrade : p ∈ H (Fin 2) K 1) :
    ∃ ξ : Fin 2 → K, binaryLinear ξ = p := by
  have covers : H (Fin 2) K 1 ≤ LinearMap.range (binaryLinearMap K) := by
    change homogeneousSubmodule (Fin 2) K 1 ≤ _
    rw [homogeneousSubmodule_one_eq_span_X]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Pi.basisFun K (Fin 2) j,Basis.constr_basis _ _ _ _⟩
  obtain ⟨ξ,eq⟩ := covers pGrade
  exact ⟨ξ,(binaryLinearMap_apply K ξ).symm.trans eq⟩

private theorem binaryLinear_grade (ξ : Fin 2 → K) : (binaryLinear ξ).IsHomogeneous 1 := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  apply Submodule.sum_mem
  intro i _
  exact (MvPolynomial.isHomogeneous_C (Fin 2) (ξ i)).mul (isHomogeneous_X K i)

def binaryPower (n : ℕ) (ξ : Fin 2 → K) : H (Fin 2) K n :=
  ⟨(binaryLinear ξ)^n, by
    change binaryLinear ξ ^ n ∈ homogeneousSubmodule (Fin 2) K n
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [one_mul] using (binaryLinear_grade K ξ).pow n⟩

def powerEvaluation (n : ℕ) :
    Module.Dual K (H (Fin 2) K n) →ₗ[K] ((Fin 2 → K) → K) where
  toFun φ ξ := φ (binaryPower K n ξ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem powerEvaluation_injective [Infinite K] (n : ℕ)
    (castNonzero : ∀ r, 0 < r → r ≤ n → (r : K) ≠ 0) :
    Function.Injective (powerEvaluation K n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro φ vanishes
  apply (Submodule.mem_bot K).mpr
  have extend : Function.Surjective ((H (Fin 2) K n).subtype.dualMap) :=
    LinearMap.dualMap_surjective_of_injective (H (Fin 2) K n).injective_subtype
  obtain ⟨F,agrees⟩ := extend φ
  have allPowers : H (Fin 2) K n ≤ F.ker := by
    change homogeneousSubmodule (Fin 2) K n ≤ _
    rw [← MvPolynomial.homogeneousSubmodule_one_pow,
      ← pure_powers_span K (H (Fin 2) K 1) n castNonzero]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨ξ,rfl⟩ := binaryLinear_onto K hu
    apply LinearMap.mem_ker.mpr
    have test := congrFun (LinearMap.mem_ker.mp vanishes) ξ
    have equality := DFunLike.congr_fun agrees (binaryPower K n ξ)
    exact equality.trans test
  apply LinearMap.ext
  intro p
  have equality := DFunLike.congr_fun agrees p
  exact equality.symm.trans (LinearMap.mem_ker.mp (allPowers p.property))

end

end KiwiLean.R402.BinaryPowerEvaluation
