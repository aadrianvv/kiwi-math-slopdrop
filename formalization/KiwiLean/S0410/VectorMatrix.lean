module

public import KiwiLean.S0410.Level

@[expose] public section

namespace KiwiLean.S0410.VectorMatrix

open Module MvPolynomial KiwiLean.S0410.VectorApolar KiwiLean.S0410.PolynomialBasis

noncomputable section

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]

def traceMatrix {d r : ℕ} (within : r ≤ d) (values : Exponent σ d → (ι → K)) :
    Matrix (ι × Exponent σ (d-r)) (Exponent σ r) K :=
  fun (i, b) a => values (exponentSum within a b) i

theorem traceMatrix_eq_toMatrix {d r : ℕ} (within : r ≤ d)
    (values : Exponent σ d → (ι → K)) :
    traceMatrix within values =
      LinearMap.toMatrix (homogeneousBasis (K:=K) r)
        ((homogeneousBasis (K:=K) (d-r)).linearMap (Pi.basisFun K ι))
        (degreePairing (traceFromValues (K:=K) values) r) := by
  classical
    apply Matrix.ext
    rintro ⟨i, b⟩ a
    have hstd (A : Matrix ι (Exponent σ (d-r)) K) (i : ι) (b : Exponent σ (d-r)) :
        (Matrix.stdBasis K ι (Exponent σ (d-r))).repr A (i, b) = A i b := by
      simp [Matrix.stdBasis]
    rw [LinearMap.toMatrix_apply]
    change values (exponentSum within a b) i = _
    rw [Module.Basis.linearMap_repr_apply, hstd, LinearMap.toMatrix_apply]
    change values (exponentSum within a b) i =
      (extendTop (traceFromValues (K:=K) values)
        ((↑(homogeneousBasis (K:=K) r a) : MvPolynomial σ K) *
         (↑(homogeneousBasis (K:=K) (d-r) b) : MvPolynomial σ K))) i
    rw [traceFromValues_mul_basis]

theorem quotientPiece_finrank_eq_traceMatrix_rank {d r : ℕ} (within : r ≤ d)
    (values : Exponent σ d → (ι → K)) :
    finrank K (quotientPiece (apolarIdeal (traceFromValues (K:=K) values)) r) =
      (traceMatrix within values).rank := by
  classical
    rw [quotientPiece_finrank (K:=K) (traceFromValues (K:=K) values) r, traceMatrix_eq_toMatrix,
    Matrix.rank_eq_finrank_range_toLin _
      ((homogeneousBasis (K:=K) (d-r)).linearMap (Pi.basisFun K ι)) (homogeneousBasis (K:=K) r),
    Matrix.toLin_toMatrix]

end

end KiwiLean.S0410.VectorMatrix
