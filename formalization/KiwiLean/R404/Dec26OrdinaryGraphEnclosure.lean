import KiwiLean.R404.Dec26OrdinaryRedGraphList
import KiwiLean.R404.Dec26OrdinaryCanonicalRawLaw

/-! Native use of one ordinary red weak graph-law inside multiple physical
rooms and both colours, under the same actual lattice/loop field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

structure OrdinaryRedRoom (ν : Measure E) [IsProbabilityMeasure ν]
    (loops : ℕ → Config → E) (a b : ℝ × ℝ) where
  sites : ℕ → Set Site
  finite : ∀ n, (sites n).Finite
  encloses : ∀ᶠ n in atTop, axialAt (mesh n) ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) ⊆ sites n
  boundary : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ domainDual (sites n) (mesh n),
    ∃ u ∈ frontier (nativeAxes ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)), dist w u < ε
  red : OrdinaryRedGraphList ν loops sites finite

theorem finite_open_from_sampled_loops {I : Type*} [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → Config) (mp : ∀ n, MeasurePreserving (F n) μ (siteLaw critical))
    (ν : Measure E) [IsProbabilityMeasure ν] (loops : ℕ → Config → E) (ml : ∀ n, Measurable (loops n))
    (X : Ω → E) (mx : Measurable X) (base : TendstoInMeasure μ (fun n z => loops n (F n z)) atTop X)
    (J : E → E) (iso : Isometry J) (reverse : ∀ n, ∀ᵐ u ∂siteLaw critical, loops n (flipColors u) = J (loops n u))
    (source : ∀ (a b o : ℝ × ℝ), aboutKernel o a b → OrdinaryRedRoom ν loops a b)
    (Q : I → Query) (accept : (I → Bool) → Prop) {h : ℝ} (pos : 0 < h) :
    ∃ d : I → ℝ, (∀ i, 0 < d i ∧ d i < h) ∧ ∃ v : ℝ, Tendsto (fun n => (siteLaw critical).real
      {x | accept fun i => decide (x ∈ (Q i).openAt (d i) (d i) n)}) atTop (𝓝 v) := by
  apply finite_open_from_ordinary_rectangles μ F mp Q _ accept pos
  intro i
  apply provider_of_enclosures (Q i)
  intro a b o good
  let B := source a b o good
  exact ⟨B.sites,B.finite,B.encloses,B.boundary,
    OrdinaryRedGraphList.from_original_loops μ F mp ν loops ml X mx J iso reverse base B.sites B.finite B.red (Q i).colour⟩

#print axioms finite_open_from_sampled_loops
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
