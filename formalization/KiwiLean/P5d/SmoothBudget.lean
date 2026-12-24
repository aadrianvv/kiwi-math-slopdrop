import KiwiLean.P5d.FiniteGaussian

/-! A local test for a smoothed partial sum. The observation noises
are independent, but all contain the same hidden sum. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory
noncomputable section

variable {d : ℕ}

def localTrial (μ G : ProbabilityMeasure (VectorD d)) (k r : ℕ)
    {I : Type} [Fintype I] (ε : I → ℝ) (f : (I → VectorD d) → ℝ) :=
  ∫ v : Fin r → VectorD d, ∫ z : I → VectorD d,
    f (fun i ↦ ε i • (∑ j, v j) + ((k:ℝ)^20) • z i)
      ∂Measure.pi (fun _ : I ↦ (G : Measure (VectorD d))) ∂packet μ r

def LocalPrice (μ G : ProbabilityMeasure (VectorD d)) (k : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (ε : I → ℝ),
    (∃ J : Finset I, J.card ≤ k+2 ∧ ∀ i ∉ J, ε i = 0) →
    (∀ i, |ε i| ≤ 1) → ∀ r : ℕ, r ≤ 2^k →
    ∀ f : (I → VectorD d) → ℝ, Measurable f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ (2:ℝ)^k) →
      localTrial μ G k r ε f ≤ (1+((k:ℝ)⁻¹)^5)*localTrial G G k r ε f + ((2:ℝ)⁻¹)^(6*k) ∧
      localTrial G G k r ε f ≤ (1+((k:ℝ)⁻¹)^5)*localTrial μ G k r ε f + ((2:ℝ)⁻¹)^(6*k)

end
end KiwiLean.P5d.Smooth