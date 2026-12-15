import KiwiLean.R402.GenericBinaryOrder
import KiwiLean.R402.RationalKernelSelection

/-!
# A genuine polynomial numerator for the first apolar equation

On the open where the degree-b apolar relation is a line, the actual
binary catalecticant has a nontrivial kernel. The generic polynomial
kernel procedure selects a nonzero vector of coefficients after
shrinking the open. Evaluation returns a genuine homogeneous binary
polynomial that spans the actual degree-b relation space.
-/

namespace KiwiLean.R402.RationalBinaryEquation

open Module MvPolynomial Matrix
open R401.ApolarTrace R401.ApolarAlgebra R401.ApolarMonomialMatrix R401.ColexRealizationShadow
open R402.ApolarChartFamily R402.GrassmannianSquareZero R402.HyperplaneSequence
open R402.GenericBinaryOrder R402.RationalKernelSelection

noncomputable section

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι]

theorem eval_catalecticant_eq_toMatrix (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    {b : ℕ} (within : b≤d-s) (x : Chart → K) :
    ((catalecticant top s e P within).map (MvPolynomial.eval x)) =
      LinearMap.toMatrix (homogeneousBasis b) (homogeneousBasis (d-s-b)).dualBasis
        (degreePairing (chartBinaryFamily top s e P x) b) := by
  let F := chartBinaryFamily top s e P x
  let values : Exponent (Fin 2) (d-s) → K := fun a => F (homogeneousBasis (d-s) a)
  have traces : traceFromValues values = F := by
    apply (homogeneousBasis (K:=K) (d-s)).ext
    exact fun a => traceFromValues_on_basis values a
  calc
    _ = traceMatrix within values := by
      ext a c
      exact eval_catalecticant_entry top s e P within x c a
    _ = _ := by
      rw [traceMatrix_eq_toMatrix,traces]

/-- The actual homogeneous relation represented by the evaluated
monomial coordinates. -/
def equationAt (b : ℕ) (R : Exponent (Fin 2) b → MvPolynomial Chart K) (x : Chart → K) :
    H (Fin 2) K b :=
  (homogeneousBasis b).equivFun.symm (MvPolynomial.eval x ∘ R)

private theorem eval_catalecticant_mulVec (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    {b : ℕ} (within : b≤d-s) (x : Chart → K) (u : H (Fin 2) K b) :
    ((catalecticant top s e P within).map (MvPolynomial.eval x)).mulVec
        ((homogeneousBasis b).equivFun u) =
      (homogeneousBasis (d-s-b)).dualBasis.equivFun (degreePairing (chartBinaryFamily top s e P x) b u) := by
  rw [eval_catalecticant_eq_toMatrix]
  simpa only [Basis.equivFun_apply] using LinearMap.toMatrix_mulVec_repr
    (homogeneousBasis b) (homogeneousBasis (d-s-b)).dualBasis
    (degreePairing (chartBinaryFamily top s e P x) b) u

/-- Select one polynomially varying representative of the real
degree-b apolar line. No root parametrization or multiplicity
regularity is assumed. -/
theorem select_binary_equation_of_line [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    {b : ℕ} (within : b≤d-s) (q : MvPolynomial Chart K) (qNe : q≠0)
    (relations : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      finrank K (idealDegree (apolarIdeal (chartBinaryFamily top s e P x)) b) = 1) :
    ∃ (R : Exponent (Fin 2) b → MvPolynomial Chart K) (q' : MvPolynomial Chart K), q'≠0 ∧
      (catalecticant top s e P within).mulVec R = 0 ∧
      ∀ x : Chart → K, MvPolynomial.eval x q' ≠ 0 →
        MvPolynomial.eval x q ≠ 0 ∧ equationAt b R x ≠ 0 ∧
        K ∙ equationAt b R x = idealDegree (apolarIdeal (chartBinaryFamily top s e P x)) b := by
  classical
  let _ : FiniteDimensional K (H (Fin 2) K b) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K b)
  let A := catalecticant top s e P within
  have positiveFiber (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) :
      ¬ Function.Injective (A.map (MvPolynomial.eval x)).mulVec := by
    let F := chartBinaryFamily top s e P x
    let L := idealDegree (apolarIdeal F) b
    have dimL : finrank K L = 1 := relations x hx
    have positiveDimension : 0 < finrank K L := by rw [dimL]; omega
    let _ : Nontrivial L := Module.finrank_pos_iff.mp positiveDimension
    obtain ⟨u,uNe⟩ := exists_ne (0 : L)
    have notZero : u.val ≠ 0 := fun zero => uNe (Subtype.ext zero)
    have killed : degreePairing F b u.val = 0 := by
      apply LinearMap.mem_ker.mp
      rw [degreePairing_ker]
      exact u.property
    let c := (homogeneousBasis b).equivFun u.val
    have zero : (A.map (MvPolynomial.eval x)).mulVec c = 0 := by
      rw [eval_catalecticant_mulVec]
      change (homogeneousBasis (d-s-b)).dualBasis.equivFun (degreePairing F b u.val) = 0
      rw [killed,map_zero]
    intro injective
    have cZero : c = 0 := injective (zero.trans (Matrix.mulVec_zero _).symm)
    exact notZero ((homogeneousBasis b).equivFun.injective (cZero.trans (map_zero _).symm))
  obtain ⟨R,q',q'Ne,polynomialKernel,evaluates⟩ := exists_polynomial_kernel_selection A q qNe positiveFiber
  refine ⟨R,q',q'Ne,polynomialKernel,?_⟩
  intro x hx
  obtain ⟨old,coordinateNe,eq⟩ := evaluates x hx
  let F := chartBinaryFamily top s e P x
  let u := equationAt b R x
  let L := idealDegree (apolarIdeal F) b
  have coords : (homogeneousBasis b).equivFun u = MvPolynomial.eval x ∘ R :=
    LinearEquiv.apply_symm_apply _ _
  have ne : u ≠ 0 := by
    intro zero
    apply coordinateNe
    rw [← coords,zero,map_zero]
  have killed : degreePairing F b u = 0 := by
    apply (homogeneousBasis (d-s-b)).dualBasis.equivFun.injective
    rw [map_zero,← eval_catalecticant_mulVec top s e P within x u,coords]
    exact eq
  have mem : u ∈ L := by
    have inKernel : u ∈ (degreePairing F b).ker := LinearMap.mem_ker.mpr killed
    rw [degreePairing_ker] at inKernel
    exact inKernel
  refine ⟨old,ne,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem)
  · exact (finrank_span_singleton ne).trans (relations x old).symm

end

end KiwiLean.R402.RationalBinaryEquation
