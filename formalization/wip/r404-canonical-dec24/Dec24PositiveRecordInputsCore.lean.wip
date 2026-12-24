import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.ReservoirProductInversion
import KiwiLean.R404.Dec24ReservoirMarginalCore

/-! The exact positive-record interface, independent of the final profile theorem. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular

/-- This final supplier is the genuinely geometric / analytic
reservoir construction. The record atom and record mass are
ordinary probabilities under the actual coloring law. -/
def PositiveRecordInputs : Prop :=
  ∀ x : ℝ, ∃ (s a c : ℝ), 0 < s ∧ 0 < a ∧ 0 < c ∧
    ∀ᶠ R : ℝ in atTop,
      let l := ⌊R/s⌋₊
      let p := nearCriticalProbability x R
      let n := ⌊R^volumeExponent⌋₊
      ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
        a*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
        ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
          c/(l:ℝ)^volumeExponent ≤ reservoirProductMass (Q.marginal i) (n-Q.exteriorMass i)


end KiwiLean.R404.Triangular
end
