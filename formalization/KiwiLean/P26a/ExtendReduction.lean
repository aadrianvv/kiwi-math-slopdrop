module

public import KiwiLean.P26a.ExtendDuality

public section

/-!
# The quotient presentation in extended bases

The vertex images generate the extended degree-one space and have
precisely the extended defining ideal. All product coefficients and
the degree tensor are images of the original constants.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Extension

noncomputable section

open GradedPencil FaceRing PencilBridge TensorProduct Module MvPolynomial

variable {F L R T n V : Type*} [Field F] [Field L] [Algebra F L] [CommRing R] [Algebra F R]
    [Fintype V] {d : ℕ} {Δ : Complex V} {θ : Fin d → V → F} {P : Pieces F R}
    (ell : P.T.baseChange L)

@[expose] def quotient (Q : QuotientData Δ θ P) :
    QuotientData Δ (fun i v => algebraMap F L (θ i v)) (pieces P ell) where
  a v := includeSub L P.T (Q.a v)
  span := span L _ Q.span
  ker := by
    have eq := eval_kernel L (vertexEval Q.a)
    rw [Q.ker, reduced_map] at eq
    simp only [vertexEval, aeval_X] at eq
    exact eq

theorem product (x y : P.T) :
    mul₁ (pieces P ell) (includeSub L P.T x) (includeSub L P.T y) =
      includeSub L P.R (mul₁ P x y) := by
  apply Subtype.ext
  erw [mul₁_coe, includeSub_coe, includeSub_coe, includeSub_coe, mul₁_coe]
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

variable [FiniteDimensional F P.R] [FiniteDimensional F P.S] (B : Based n T P)

theorem generated :
    Submodule.span L (Set.range (fun ij : T × T =>
      mul₁ (pieces P ell) (basis L B.t ij.1) (basis L B.t ij.2))) = ⊤ := by
  simp only [basis_apply, product]
  exact span L _ B.gen

theorem product_repr (i j : T) (k : n) :
    algebraMap F L (B.r.repr (mul₁ P (B.t i) (B.t j)) k) =
    (basis L B.r).repr (mul₁ (pieces P ell) (basis L B.t i) (basis L B.t j)) k := by
  rw [basis_apply, basis_apply, product, basis_repr]

variable (L) in
theorem trace (i j : n) (k : T) :
    algebraMap F L (B.deg (((B.t k : R) * B.r i) * B.r j)) =
      degree L B.deg (((↑(basis L B.t k) : L ⊗[F] R) * basis L B.r i) * basis L B.r j) := by
  rw [basis_apply, basis_apply, basis_apply, includeSub_coe, includeSub_coe, includeSub_coe,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    degree_apply, mul_one]

theorem sum [Fintype T] (Q : QuotientData Δ θ P) (h : P.ell = ∑ v, Q.a v) (i : T) :
    algebraMap F L (B.t.equivFun P.ell i) =
      (basis L B.t).equivFun (∑ v, (quotient ell Q).a v) i := by
  have eq : ∑ v, (quotient ell Q).a v = includeSub L P.T P.ell := by
    rw [h, map_sum]
    rfl
  erw [eq, Basis.equivFun_apply, Basis.equivFun_apply, basis_repr]

#print axioms quotient
#print axioms generated
#print axioms trace

end
end KiwiLean.P26a.Extension
