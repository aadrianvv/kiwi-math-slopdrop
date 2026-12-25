import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! Every finite real ray matrix can be perturbed by an arbitrarily
small scalar multiple of a single fixed Vandermonde matrix so every
d-column minor is nonzero. The proof avoids all finitely many determinant
polynomial roots simultaneously. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Matrix Polynomial Set
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ}

def sparkDirection : Matrix (Fin d) V ℝ :=
  fun i v => ((Fintype.equivFin V v).val : ℝ)^i.val

theorem sparkDirection_minor (f : Fin d ↪ V) :
    ((sparkDirection (V:=V) (d:=d)).submatrix id f).det ≠ 0 := by
  let x (v : V) : ℝ := ((Fintype.equivFin V v).val : ℝ)
  have inj : Function.Injective x := by
    intro i j h
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    change (((Fintype.equivFin V i).val : ℝ)) = ((Fintype.equivFin V j).val : ℝ) at h
    exact_mod_cast h
  change (Matrix.vandermonde (x ∘ f)).transpose.det ≠ 0
  rw [Matrix.det_transpose,Matrix.det_vandermonde_ne_zero_iff]
  exact inj.comp f.injective

def minorPolynomial (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V) : Polynomial ℝ :=
  Matrix.det (((Polynomial.X : Polynomial ℝ)) • ((sparkDirection (V:=V) (d:=d)).submatrix id f).map (Polynomial.C : ℝ → Polynomial ℝ) +
    (M.submatrix id f).map (Polynomial.C : ℝ → Polynomial ℝ))

theorem minorPolynomial_ne (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V) :
    minorPolynomial M f ≠ 0 := by
  intro h
  have nz := sparkDirection_minor f
  have e := congrArg (fun p : Polynomial ℝ => p.coeff d) h
  have e' : (minorPolynomial M f).coeff d =
      ((sparkDirection (V:=V) (d:=d)).submatrix id f).det := by
    unfold minorPolynomial
    simpa using coeff_det_X_add_C_card ((sparkDirection (V:=V) (d:=d)).submatrix id f) (M.submatrix id f)
  rw [e',Polynomial.coeff_zero] at e
  exact nz e

theorem minorPolynomial_eval (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V) (t : ℝ) :
    (minorPolynomial M f).eval t = ( (t • sparkDirection + M).submatrix id f).det := by
  unfold minorPolynomial
  change Polynomial.evalRingHom t (Matrix.det (((Polynomial.X : Polynomial ℝ)) • ((sparkDirection (V:=V) (d:=d)).submatrix id f).map (Polynomial.C : ℝ → Polynomial ℝ) + (M.submatrix id f).map (Polynomial.C : ℝ → Polynomial ℝ))) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.smul_apply,Matrix.add_apply,Matrix.map_apply,
    Matrix.submatrix_apply,smul_eq_mul]
  exact mul_comm _ _

theorem full_spark_perturbation (M : Matrix (Fin d) V ℝ) {ε : ℝ} (pos : 0<ε) :
    ∃ t : ℝ, 0<t ∧ t<ε ∧ ∀ f : Fin d ↪ V,
      ((t • sparkDirection + M).submatrix id f).det ≠ 0 := by
  classical
  let _ : Fintype (Fin d ↪ V) := Fintype.ofFinite _
  let T : Finset ℝ := Finset.univ.biUnion (fun f : Fin d ↪ V => (minorPolynomial M f).roots.toFinset)
  obtain ⟨t,ht,nt⟩ := (Set.Ioo_infinite pos).exists_notMem_finset T
  refine ⟨t,ht.1,ht.2,fun f => ?_⟩
  rw [← minorPolynomial_eval]
  intro z
  exact nt (Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (minorPolynomial_ne M f)).mpr z)⟩)

#print axioms full_spark_perturbation
end KiwiLean.R420.Wall
