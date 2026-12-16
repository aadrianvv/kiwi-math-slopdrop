module

public import KiwiLean.R192.GaussianDiagonal
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # The actual positive matrix Gaussian determinant integral for §4 -/

namespace KiwiLean.R192.GaussianQuadraticIntegral

open Matrix MeasureTheory GaussianDiagonal
open scoped BigOperators InnerProductSpace
noncomputable section
variable {n : ℕ}

def quadratic (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, Matrix.toEuclideanLin A x⟫_ℝ

theorem quadratic_eq_dot (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadratic A x = dotProduct (WithLp.ofLp x) (A *ᵥ (WithLp.ofLp x)) := by
  unfold quadratic
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private theorem eigen_repr_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    h.eigenvectorBasis.repr (Matrix.toEuclideanLin A x) i =
      h.eigenvalues i * h.eigenvectorBasis.repr x i := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr h
  have he : Matrix.toEuclideanLin A (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    ← hsym (h.eigenvectorBasis i) x, he, real_inner_smul_left]

theorem quadratic_in_eigen_coordinates (A : Matrix (Fin n) (Fin n) ℝ)
    (h : A.IsHermitian) (x : Fin n → ℝ) :
    quadratic A (h.eigenvectorBasis.repr.symm (WithLp.toLp 2 x)) =
      ∑ i, h.eigenvalues i * x i ^ 2 := by
  let y := h.eigenvectorBasis.repr.symm (WithLp.toLp 2 x)
  change quadratic A y = ∑ i, h.eigenvalues i * x i ^ 2
  unfold quadratic
  rw [← h.eigenvectorBasis.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have hy : (h.eigenvectorBasis.repr y) i = x i := by
    change (h.eigenvectorBasis.repr (h.eigenvectorBasis.repr.symm (WithLp.toLp 2 x))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [Pi.star_apply, star_trivial, eigen_repr_toEuclideanLin, hy]
  ring

theorem integral_positive_quadratic (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(quadratic A x))) =
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt A.det := by
  let h := hA.isHermitian
  let e := h.eigenvectorBasis.repr.symm
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hd : A.det = ∏ i, h.eigenvalues i := by simpa using h.det_eq_prod_eigenvalues
  rw [hd, ← integral_weighted_squares h.eigenvalues hA.eigenvalues_pos]
  apply integral_congr_ae
  filter_upwards with x
  rw [quadratic_in_eigen_coordinates]

theorem integrable_positive_quadratic (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-(quadratic A x))) := by
  let h := hA.isHermitian
  let e := h.eigenvectorBasis.repr.symm
  rw [← e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hp : Integrable (fun x : Fin n → ℝ =>
      ∏ i, Real.exp (-h.eigenvalues i * x i ^ 2)) :=
    Integrable.fin_nat_prod (fun i => integrable_exp_neg_mul_sq (hA.eigenvalues_pos i))
  simp only [Function.comp_def, e, quadratic_in_eigen_coordinates,
    ← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  exact hp

theorem lintegral_positive_quadratic (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp (-(quadratic A x)))) =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt A.det) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_positive_quadratic A hA)
    (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)), integral_positive_quadratic A hA]

end
end KiwiLean.R192.GaussianQuadraticIntegral
