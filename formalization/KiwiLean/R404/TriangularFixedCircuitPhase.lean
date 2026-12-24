import KiwiLean.R404.TriangularFixedCircuitSelection
import KiwiLean.R404.ReservoirRecordTrialBound

/-! Literal deterministic wired outer circuit and unconditional fresh
test law. Hidden characteristic gaps are stated for the ordinary
single-reservoir law, not for the random outer record. -/

noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)
variable (henv : ∀ j : Fin (reservoirStripCount l t), ExteriorEnvelope (C.forcedStripCenter ht h j) t)
  {seed : Site} (hs : seed ∈ C.boundary)

def fixedCircuitPartition (p : Set.Icc (0:ℝ) 1) :
    let X := C.fixedCircuitSelection ht h henv hs
    ReservoirPartition (siteLaw p) Set.univ X.volume X.Code := by
  let X := C.fixedCircuitSelection ht h henv hs
  exact
    { X.partition p with
      covers := by
        have hCov := X.covers
        rw [C.fixedCircuitSelection_successful ht h henv hs] at hCov
        exact hCov }

theorem fixedCircuit_characteristic_le (p : Set.Icc (0:ℝ) 1)
    (θ : ℝ) {s q : ℝ} (hs₀ : 0 ≤ s)
    (htest : ∀ j : Fin (reservoirStripCount l t),
      q ≤ (colorsOnLaw (C.chosenStripSites j) p).real (C.chosenStripTest ht h j))
    (hgap : let X := C.fixedCircuitSelection ht h henv hs
      ∀ a : X.Code, siteLaw p (X.record a) ≠ 0 → ∀ i : Fin (X.count a),
        ‖∫ k, latticePhase θ k ∂((X.layoutOf a).wiredMassLaw (X.activeIndex a i) p)‖ ≤ Real.exp (-s)) :
    let X := C.fixedCircuitSelection ht h henv hs
    ‖shellCharacteristic (measuredShellMass (siteLaw p) Set.univ X.volume) θ‖ ≤
      Real.exp (-(1 - Real.exp (-s)) * q * (reservoirStripCount l t : ℝ)) := by
  let X := C.fixedCircuitSelection ht h henv hs
  let R := C.fixedCircuitPartition ht h henv hs p
  let E := C.chosenStripEvent ht h
  have hE (j : Fin (reservoirStripCount l t)) : MeasurableSet (E j) :=
    (C.chosenStripTest_measurable ht h j).preimage
      (measurePreserving_readColors (C.chosenStripSites j) p).measurable
  have hprob (j : Fin (reservoirStripCount l t)) : q ≤ (siteLaw p).real (E j) := by
    change q ≤ (siteLaw p).real (freshTrialEvent C.chosenStripSites (C.chosenStripTest ht h) j)
    rw [freshTrialEvent, ← map_measureReal_apply
      (measurePreserving_readColors (C.chosenStripSites j) p).measurable
      (C.chosenStripTest_measurable ht h j),
      (measurePreserving_readColors (C.chosenStripSites j) p).map_eq]
    exact htest j
  have hv := C.fixedCircuitSelection_volume_measurable ht h henv hs
  have hf (ω : Config) : X.volume ω ≠ ⊤ :=
    X.volume_ne_top_of_select (m := C.forceStripModeOf ht h ω) rfl
  have hi := independent_wiredStrip_tests p C.chosenStripSites
    (C.chosenStripSites_pairwise ht) (C.chosenStripTest ht h) (C.chosenStripTest_measurable ht h)
  have hg (a : X.Code) (hm : siteLaw p (R.record a) ≠ 0) (i : Fin (R.count a)) :
      ‖∫ ω, latticePhase θ (R.hiddenMass a i ω) ∂(siteLaw p)[|R.record a]‖ ≤ Real.exp (-s) := by
    change ‖∫ ω, latticePhase θ (X.hiddenMass a i ω) ∂(siteLaw p)[|X.record a]‖ ≤ Real.exp (-s)
    rw [← integral_map (X.measurable_hiddenMass a i).aemeasurable
      (measurable_of_countable (latticePhase θ)).aestronglyMeasurable, X.conditional_wiredMassLaw p hm i]
    exact hgap a hm i
  have hc (a : X.Code) : ∀ᵐ ω ∂(siteLaw p).restrict (R.record a), trialCount E ω ≤ (R.count a : ℝ) :=
    (ae_restrict_mem (X.measurable_record a)).mono
      (fun _ hw => C.fixedCircuitSelection_trialCount_le_count ht h henv hs hw)
  simpa only [Fintype.card_fin] using
    record_shellCharacteristic_le_actual_trials R hv hf θ hs₀ hg E hE hi hprob hc

#print axioms fixedCircuit_characteristic_le
end AnnularCandidate
end KiwiLean.R404.Triangular
