import KiwiLean.P5d.BrownianExistence
import KiwiLean.P5d.ExponentUpper

/-! No separate comparison law is needed for the walk's exponent upper bounds. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

theorem WalkIID.upper_with_limit (h : WalkIID X (P : Measure Ω)) :
    ∃ B : ProbabilityMeasure (WalkPath d), BrownianMesh X (P : Measure Ω) B ∧
      Tendsto (dyadicLaw P X) atTop (𝓝 B) ∧
      Tendsto (fun m : ℕ ↦ logb 2 (a B m) / m) atTop (𝓝 (gamma B)) ∧
      (limsup (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop ≤ gamma B ∧
        limsup (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop ≤ gamma B) ∧
      (∀ᵐ ω ∂(P : Measure Ω),
        limsup (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop ≤ gamma B ∧
        limsup (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop ≤ gamma B) := by
  obtain ⟨B,hB,hlim⟩ := h.dyadic_limit
  exact ⟨B,hB,hlim,hB.exponent,h.expected_upper hB,h.ae_upper hB⟩

#print axioms WalkIID.upper_with_limit
end
end KiwiLean.P5d
