import KiwiLean.P5e.PlanarWalkTransfer
import KiwiLean.P5d.CanonicalExponent

/-! Discharge the single planar Gaussian gap using the P5d assembly.
No cone estimate, strong approximation or Hausdorff attainment theorem
enters the walk identification. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Filter Real Matrix
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X : Ω → ℕ → VectorD 2} {c : ℝ}

theorem standard_planar_gap : GapComplete (wiener unitCov) 2 := by
  have hi := stream_iid unitCov
  have hv := stream_covariance (show unitCov.PosSemidef from PosSemidef.one)
  have h := hi.gap_complete (wiener_spec unitCov) (hi.full_of_posDef PosDef.one hv) le_rfl
  rwa [unit_trace hi hv] at h

theorem isotropic_limits (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov) :
    PlanarLimits P X :=
  isotropic_limits_of_gap h hc he standard_planar_gap

theorem isotropic_gamma (hc : 0 < c) :
    gamma (wiener (c • unitCov)) = gamma (wiener unitCov) := by
  have hp : (c • unitCov).PosDef := scalar_posDef PosDef.one hc
  have hi := stream_iid (c • unitCov)
  have hv := stream_covariance hp.posSemidef
  exact tendsto_nhds_unique (hi.common_exponent le_rfl hp hv).1
    (isotropic_limits hi hc hv).1

theorem simple_limits {Y : Ω → ℕ → Simple.Direction 2} (hm : Measurable Y)
    (hi : iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω))
    (hd : ∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions 2) (P : Measure Ω)) :
    PlanarLimits P (Simple.steps Y) :=
  simple_limits_of_gap hm hi hd standard_planar_gap

theorem isotropic_interval (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov)
    {ε : ℝ} (hε : 0 < ε) (hl : (1+ε)/3 ≤ gamma (wiener unitCov)) :
    1/3 < gamma (wiener unitCov) ∧ gamma (wiener unitCov) < 1/2 ∧ PlanarLimits P X :=
  ⟨by linarith,standard_planar_gamma_lt_half,isotropic_limits h hc he⟩

#print axioms standard_planar_gap
#print axioms isotropic_gamma
#print axioms simple_limits
#print axioms isotropic_interval
end
end KiwiLean.P5e
