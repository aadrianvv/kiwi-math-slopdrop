import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic

open scoped BigOperators Matrix
namespace KiwiLean.Wave1_1

/-- A homogeneous determinant certifies that the non-base vertices of a
simplex give independent differences from the base vertex. -/
theorem simplex_differences_independent
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [DecidableEq I] (b : OrthonormalBasis I ℝ E)
    (s : Option I → E)
    (hdet : Matrix.det (fun (i j : Option I) => i.elim (1 : ℝ) (fun k => b.repr (s j) k) :
      Matrix (Option I) (Option I) ℝ) ≠ 0) :
    LinearIndependent ℝ (fun i : I => s (some i) - s none) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let A : Matrix (Option I) (Option I) ℝ :=
    fun i j => i.elim 1 (fun k => b.repr (s j) k)
  let e : Option I → ℝ := fun j => j.elim (-(∑ k, a k)) a
  have he : A.mulVec e = A.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    ext j
    change (∑ k, A j k * e k) = 0
    rw [Fintype.sum_option]
    cases j with
    | none => simp [A, e]
    | some j =>
      let f := b.toBasis.coord j
      have H := congrArg f ha
      simp only [map_sum, map_smul, smul_eq_mul, map_sub, map_zero] at H
      have hf (x : E) : f x = b.repr x j := b.coe_toBasis_repr_apply x j
      simp_rw [hf] at H
      simp only [A, e, Option.elim_some, Option.elim_none]
      simp_rw [mul_sub] at H
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at H
      rw [mul_neg]
      linarith [mul_comm (b.repr (s none) j) (∑ k, a k), H,
        show (∑ k, b.repr (s (some k)) j * a k) = (∑ k, a k * b.repr (s (some k)) j) by
          simp_rw [mul_comm]]
  have hzero := (Matrix.mulVec_injective_of_det_ne_zero hdet) he
  exact congrFun hzero (some i)

#print axioms simplex_differences_independent
end KiwiLean.Wave1_1

