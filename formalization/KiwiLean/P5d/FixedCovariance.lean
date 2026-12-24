import KiwiLean.P5d.GainAssembly
import KiwiLean.P5d.TwoSided

/-! Fixed-covariance walk exponents. The only probabilistic inputs
are the original centered finite-variance iid increment hypotheses and
a continuous Brownian comparison law with the corresponding covariance
on uniform grids. No invariance principle, moment comparison, grid
certificate or shear inequality is assumed. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem WalkIID.fixed_covariance (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop (𝓝 (gamma B)) ∧
    Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop (𝓝 (gamma B)) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop (𝓝 (gamma B)) ∧
      Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop (𝓝 (gamma B)) := by
  have hh := h.gap_complete hB hf hd
  obtain ⟨hl,hu⟩ := h.expected_limits hB hh
  exact ⟨hl,hu,h.ae_limits hB hh⟩

#print axioms WalkIID.fixed_covariance
end
end KiwiLean.P5d
