import KiwiLean.R404.Dec26OrdinaryLoopOnlyCoupling
import KiwiLean.R404.Dec26OrdinaryGraphEnclosure

/-! No copied lattice-state coordinate, no topology identification between
two quad conventions, no sampled colour-flipped configuration as input.
A coupling of the *ordinary oriented loops alone* and their red-component
weak graph law in the selected rooms suffice for every finite program on
the actual original critical bit field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem finite_open_from_ordinary_loops {I : Type*} [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (loops : ℕ → Config → E) (ml : ∀ n, Measurable (loops n))
    (U : ℕ → Ω → E) (law : ∀ n, MeasurePreserving (U n) μ ((siteLaw critical).map (loops n)))
    (X : Ω → E) (mx : Measurable X) (base : TendstoInMeasure μ U atTop X)
    (J : E → E) (iso : Isometry J) (reverse : ∀ n, ∀ᵐ u ∂siteLaw critical, loops n (flipColors u) = J (loops n u))
    (source : ∀ (a b o : ℝ × ℝ), aboutKernel o a b → OrdinaryRedRoom ν loops a b)
    (Q : I → Query) (accept : (I → Bool) → Prop) {h : ℝ} (pos : 0 < h) :
    ∃ d : I → ℝ, (∀ i, 0 < d i ∧ d i < h) ∧ ∃ v : ℝ, Tendsto (fun n => (siteLaw critical).real
      {x | accept fun i => decide (x ∈ (Q i).openAt (d i) (d i) n)}) atTop (𝓝 v) := by
  obtain ⟨F,mp,coupled⟩ := KiwiLean.R404.OrdinaryGraph.coupled_original_fields μ (siteLaw critical) loops ml U law X mx base
  exact finite_open_from_sampled_loops _ F mp ν loops ml (X ∘ Prod.fst) (mx.comp measurable_fst) coupled
    J iso reverse source Q accept pos

#print axioms finite_open_from_ordinary_loops
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
