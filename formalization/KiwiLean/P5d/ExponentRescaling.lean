import KiwiLean.P5d.CanonicalExponent
import KiwiLean.P5d.PositiveRescaling

/-! The covariance parameter only matters up to positive diagonal
congruence. In particular any scalar multiple of the identity, including
the covariance of the unrescaled simple walk, gives the same exponent. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Matrix Real
open scoped Topology
noncomputable section

variable {d : ℕ} {u : VectorD d} {Ω : Type} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}
    {S : Matrix (Fin d) (Fin d) ℝ}

theorem exponent_diagonal (hd : 2 ≤ d) (hs : S.PosDef) (hu : ∀ i, 0 < u i) :
    exponent (diagonal u * S * diagonal u) = exponent S := by
  let Q := streamLaw S
  let Y := fun ω : GaussianStream d ↦ reweight u ∘ streamSteps ω
  have he : stepCovariance Y (Q : Measure (GaussianStream d)) =
      diagonal u * S * diagonal u := by
    unfold Y Q
    rw [reweight_covariance,stream_covariance hs.posSemidef]
  have hw := ((stream_iid S).common_exponent hd hs (stream_covariance hs.posSemidef)).1
  have ht := (((stream_iid S).reweighted u).common_exponent hd (reweight_posDef hs hu) he).1
  have ha : expectedStrict Q Y = expectedStrict Q streamSteps := by
    funext n
    unfold expectedStrict countMean
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      congrArg (fun x : ℕ ↦ (x:ℝ)) (reweight_strict hu (streamSteps ω) n))
  change Tendsto (fun n : ℕ ↦ log (expectedStrict Q Y n) / log n) atTop
    (𝓝 (exponent (diagonal u * S * diagonal u))) at ht
  rw [ha] at ht
  exact tendsto_nhds_unique ht hw

theorem exponent_scalar (hd : 2 ≤ d) (hs : S.PosDef) {c : ℝ} (hc : 0 < c) :
    exponent (c • S) = exponent S := by
  rw [← diagonal_sqrt_mul S hc]
  exact exponent_diagonal hd hs (fun _ ↦ Real.sqrt_pos.mpr hc)

theorem WalkIID.isotropic_exponent (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop
      (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
    Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop
      (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop
        (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop
        (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hi : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := PosDef.one
  have ht := h.common_exponent hd (scalar_posDef hi hc) he
  rwa [exponent_scalar hd hi hc] at ht

#print axioms exponent_diagonal
#print axioms exponent_scalar
#print axioms WalkIID.isotropic_exponent
end
end KiwiLean.P5d
