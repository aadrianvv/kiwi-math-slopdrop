import KiwiLean.R192.FiniteDirectionMeasure
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Exact finite-atomic approximants on the sphere

The same Borel map controls each direction, yields positive weighted atoms,
and approximates the complete norm-power integral uniformly in the unit test
vector. In particular there is no selection of an unrelated coupling. -/
namespace KiwiLean.R192.SphereApproximation
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

def powerKernel (p : ℝ) (u x : Sphere E) : ℝ := |⟪(u : E), (x : E)⟫_ℝ| ^ p

variable [MeasurableSpace E] [BorelSpace E]

theorem exists_atomic_approximation [Nonempty (Sphere E)]
    (μ : Measure (Sphere E)) [IsFiniteMeasure μ] {p ε ρ : ℝ}
    (hp : 0 ≤ p) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (f : Sphere E → Sphere E) (s : Finset (Sphere E)),
      Measurable f ∧ (∀ u, dist u (f u) < ρ) ∧
      (∀ u ∈ s, 0 < (μ.map f) {u} ∧ (μ.map f) {u} < ∞) ∧
      (μ.map f = ∑ u ∈ s, (μ.map f) {u} • Measure.dirac u) ∧
      ∀ x : Sphere E, |(∫ u, powerKernel p u x ∂μ.map f) -
        (∫ u, powerKernel p u x ∂μ)| < ε := by
  let _ : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let k : Sphere E × Sphere E → ℝ := fun q => powerKernel p q.1 q.2
  have hk : Continuous k := by
    change Continuous (fun q : Sphere E × Sphere E =>
      |⟪(q.1 : E), (q.2 : E)⟫_ℝ| ^ p)
    exact (((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).abs.rpow_const fun _ => Or.inr hp)
  obtain ⟨f, hfm, hff, hfd, hfi⟩ := UniformDirectionIntegrals.uniform_pushforward μ k hk hε hρ
  obtain ⟨s, hs, heq⟩ := FiniteDirectionMeasure.finite_pushforward_atoms μ hfm hff
  exact ⟨f, s, hfm, hfd, fun u hu => (hs u hu).2, heq, hfi⟩

end
end KiwiLean.R192.SphereApproximation
