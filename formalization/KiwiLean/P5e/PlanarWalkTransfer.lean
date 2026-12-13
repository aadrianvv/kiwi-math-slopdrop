import KiwiLean.P5e.PlanarWalkUpper
import KiwiLean.P5d.TwoSided
import KiwiLean.P5d.SimpleModel

/-! Conditional bridge to all isotropic walks. The same single Gaussian
gap condition suffices for every centered law, regardless of scale. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Filter Real Matrix
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X : Ω → ℕ → VectorD 2} {c : ℝ}

def PlanarLimits (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD 2) : Prop :=
  Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop
    (𝓝 (gamma (wiener unitCov))) ∧
  Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop
    (𝓝 (gamma (wiener unitCov))) ∧
  ∀ᵐ ω ∂(P : Measure Ω),
    Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop
      (𝓝 (gamma (wiener unitCov))) ∧
    Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop
      (𝓝 (gamma (wiener unitCov)))

theorem unit_trace (h : WalkIID X (P : Measure Ω))
    (he : stepCovariance X (P : Measure Ω) = unitCov) :
    traceVariance X (P : Measure Ω) = 2 := by
  have hd (i : Fin 2) : ProbabilityTheory.variance (fun ω ↦ X ω 0 i) (P : Measure Ω) = 1 := by
    have hm : AEMeasurable (fun ω ↦ X ω 0 i) (P : Measure Ω) :=
      (h.finite i).aestronglyMeasurable.aemeasurable
    rw [← covariance_self hm]
    change stepCovariance X (P : Measure Ω) i i = 1
    rw [he]
    simp [unitCov]
  norm_num [traceVariance,Fin.sum_univ_two,hd]

theorem isotropic_limits_of_gap (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov)
    (hg : GapComplete (wiener unitCov) 2) : PlanarLimits P X := by
  let u : VectorD 2 := fun _ ↦ √(c⁻¹)
  have hu : ∀ i, 0 < u i := fun _ ↦ Real.sqrt_pos.mpr (inv_pos.mpr hc)
  let Y := fun ω ↦ reweight u ∘ X ω
  have hy : WalkIID Y (P : Measure Ω) := h.reweighted u
  have hv : stepCovariance Y (P : Measure Ω) = unitCov := by
    unfold Y u
    rw [reweight_covariance,he,diagonal_sqrt_mul _ (inv_pos.mpr hc),inv_smul_smul₀ hc.ne']
  have hb := hy.wiener_mesh PosSemidef.one hv
  have hg' : GapComplete (wiener unitCov) (traceVariance Y (P : Measure Ω)) := by
    rwa [unit_trace hy hv]
  obtain ⟨hl,hu'⟩ := hy.expected_limits hb hg'
  have ha := hy.ae_limits hb hg'
  simp only [Y,expectedStrict,expectedWeak,countMean,reweight_strict hu,reweight_weak hu]
    at hl hu' ha
  exact ⟨hl,hu',ha⟩

theorem simple_limits_of_gap {Y : Ω → ℕ → Simple.Direction 2} (hm : Measurable Y)
    (hi : iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω))
    (hd : ∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions 2) (P : Measure Ω))
    (hg : GapComplete (wiener unitCov) 2) : PlanarLimits P (Simple.steps Y) :=
  isotropic_limits_of_gap (Simple.iid hm hi hd)
    (show 0 < (↑(2:ℕ):ℝ)⁻¹ by positivity) (Simple.covariance (Y := Y) (hd 0)) hg

#print axioms isotropic_limits_of_gap
#print axioms simple_limits_of_gap
end
end KiwiLean.P5e
