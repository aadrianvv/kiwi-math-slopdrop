module

public import KiwiLean.R192.StrictCountableReplacement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# R192 §2: transport the finite directional sample to the anchor frame

An invertible normalization and a positive scale for each sample
do not decrease the number of lines needed to contain the vectors.
Apply the checked geometric pair selection in these actual
coordinates. A symmetric congruence also preserves the rank-one
factorization with precisely the square-root jump scale.
-/

namespace KiwiLean.R192.NormalizedPairGeometry

open Matrix Set
open R192.ResolventMonotonicity R192.StrictGeometricPair R192.StrictCountableReplacement
open scoped MatrixOrder Matrix.Norms.L2Operator

noncomputable section
variable {n : ℕ}

def transformed (P : Mat n) (c : ℝ) (u : Fin n → ℝ) : Fin n → ℝ := c • (P *ᵥ u)

theorem congruence_rankOne (P : Mat n) (symmetric : Pᵀ = P) {t : ℝ} (nonneg : 0 ≤ t)
    (u : Fin n → ℝ) :
    P * (t • vecMulVec u u) * P =
      vecMulVec (transformed P (Real.sqrt t) u) (transformed P (Real.sqrt t) u) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, symmetric, transformed, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, Real.mul_self_sqrt nonneg]

/-- A post-normalization strict pair follows from the original
sample requiring more than n lines. The *same* invertible matrix
acts on all vectors, but each scale can be different. -/
theorem witness_of_transformed_sample {ι : Type*} {m : ℕ}
    (embed : Fin m ↪ ι) (u : Fin m → Fin n → ℝ) (nonzero : ∀ i, u i ≠ 0)
    (noCover : ¬ CoveredByLines (Set.range u) n)
    (P : Mat n) (unitP : IsUnit P) (scale : Fin m → ℝ) (nonzeroScale : ∀ i, scale i ≠ 0)
    (V : ι → Mat n) (atom : ∀ i, V (embed i) =
      vecMulVec (transformed P (scale i) (u i)) (transformed P (scale i) (u i))) :
    HasWitness V := by
  let invertibleP := P.invertibleOfIsUnitDet ((Matrix.isUnit_iff_isUnit_det P).mp unitP)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (P.toLinearEquiv' invertibleP).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let z (i : Fin m) : EuclideanSpace ℝ (Fin n) := scale i • e (u i)
  have zNonzero (i : Fin m) : z i ≠ 0 :=
    smul_ne_zero (nonzeroScale i) (fun zero => nonzero i (e.map_eq_zero_iff.mp zero))
  have region : Set.range (fun i => e (u i)) = e '' Set.range u := Set.range_comp' e u
  have zNoCover : ¬ CoveredByLines (Set.range z) n := by
    intro h
    apply noCover
    have unscaled := (coveredByLines_range_smul_iff (fun i => e (u i)) scale nonzeroScale n).mp h
    rw [region] at unscaled
    exact (coveredByLines_image_linearEquiv_iff e).mp unscaled
  have coords (i : Fin m) : (WithLp.ofLp (z i) : Fin n → ℝ) = transformed P (scale i) (u i) := by
    change scale i • (P.toLinearEquiv' invertibleP) (u i) = _
    rw [show (P.toLinearEquiv' invertibleP) (u i) = Matrix.toLin' P (u i) from
      congrArg (fun f : Module.End ℝ (Fin n → ℝ) => f (u i)) (Matrix.toLinearEquiv'_apply P invertibleP),
      Matrix.toLin'_apply]
    rfl
  obtain ⟨i,j,different,parallel,orthogonal⟩ := exists_coordinate_pair_of_not_covered z zNonzero zNoCover
  exact ⟨embed i, embed j, transformed P (scale i) (u i), transformed P (scale j) (u j),
    embed.injective.ne different, atom i, atom j,
      by simpa only [coords] using parallel, by simpa only [coords] using orthogonal⟩

end
end KiwiLean.R192.NormalizedPairGeometry
