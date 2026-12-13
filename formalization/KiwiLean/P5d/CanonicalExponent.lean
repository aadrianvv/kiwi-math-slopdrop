import KiwiLean.P5d.CanonicalBrownian
import KiwiLean.P5d.FixedCovariance

/-! Common exponent in terms of just a positive definite covariance
matrix. The reference law is constructed, not an additional input. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

theorem WalkIID.full_of_posDef (h : WalkIID X (P : Measure Ω))
    (hs : S.PosDef) (he : stepCovariance X (P : Measure Ω) = S) :
    FullCovariance X (P : Measure Ω) := by
  intro L hn
  rw [h.variance_matrix,he]
  exact hs.dotProduct_mulVec_pos (weights_ne_zero hn)

def exponent (S : Matrix (Fin d) (Fin d) ℝ) : ℝ := gamma (wiener S)

theorem WalkIID.common_exponent (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef) (he : stepCovariance X (P : Measure Ω) = S) :
    Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop (𝓝 (exponent S)) ∧
    Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop (𝓝 (exponent S)) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop (𝓝 (exponent S)) ∧
      Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop (𝓝 (exponent S)) :=
  h.fixed_covariance (h.wiener_mesh hs.posSemidef he) (h.full_of_posDef hs he) hd

#print axioms WalkIID.full_of_posDef
#print axioms WalkIID.common_exponent
end
end KiwiLean.P5d
