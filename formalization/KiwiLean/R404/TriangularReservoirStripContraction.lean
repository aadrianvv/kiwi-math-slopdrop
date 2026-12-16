import KiwiLean.R404.TriangularReservoirStripChoices

/-! A canonical set of prescribed-circuit strip tests. The contraction
bound has no constant loss from a bad-count comparison: fresh strip
successes contribute one factor directly to the Laplace transform. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate

variable {l t : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)

def chosenReservoirStrip (j : Fin (reservoirStripCount l t)) : ChosenReservoirStrip C j :=
  Classical.choice (C.exists_chosenReservoirStrip ht h j)

def chosenStripSites (j : Fin (reservoirStripCount l t)) : Set Site :=
  C.val.wiredStripCore 0 t (reservoirStripCenter j)

def chosenStripTest (j : Fin (reservoirStripCount l t)) :
    Set (C.chosenStripSites j → Bool) :=
  C.val.wiredStripAttachment 0 t (reservoirStripCenter j) (C.chosenReservoirStrip ht h j).center

def chosenStripEvent (j : Fin (reservoirStripCount l t)) : Set Config :=
  freshTrialEvent C.chosenStripSites (C.chosenStripTest ht h) j

include ht in
theorem chosenStripSites_pairwise : Pairwise (Disjoint on C.chosenStripSites (t := t)) := by
  intro i j hij
  exact (reservoirStrip_disjoint ht hij).mono Set.inter_subset_right Set.inter_subset_right

theorem chosenStripTest_measurable (j : Fin (reservoirStripCount l t)) :
    MeasurableSet (C.chosenStripTest ht h j) :=
  C.val.measurableSet_wiredStripAttachment 0 t (reservoirStripCenter j)
    (C.chosenReservoirStrip ht h j).center C.finite_inside

theorem characteristic_le_of_actual_strip_trials (ht20 : 20 ≤ t) (p : Set.Icc (0:ℝ) 1)
    {c₁ c₂ c₃ s : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (hs : 0 ≤ s)
    (hCross : ∀ j : Fin (reservoirStripCount l t),
      let d := C.chosenReservoirStrip ht h j
      let S := stripTrialDomain t (reservoirStripCenter j) d.peak
      c₁ ≤ (colorsOnLaw S p).real (smallCircuitTrial S d.center t) ∧
      c₂ ≤ (colorsOnLaw S p).real (largeCircuitTrial S d.peak t) ∧
      c₃ ≤ (colorsOnLaw S p).real (bridgeWalkTrial S d.peak d.center t))
    {N : Config → ℝ} (hN : AEStronglyMeasurable N (siteLaw p))
    (hdom : ∀ᵐ ω ∂siteLaw p, trialCount (C.chosenStripEvent ht h) ω ≤ N ω)
    {z : ℂ} (hPhase : ‖z‖ ≤ ∫ ω, Real.exp (-s*N ω) ∂siteLaw p) :
    ‖z‖ ≤ Real.exp (-(1-Real.exp (-s))*(c₁*c₂*c₃)*((l:ℝ)/(1200*(t:ℝ)))) := by
  have H (j : Fin (reservoirStripCount l t)) :
      c₁*c₂*c₃ ≤ (colorsOnLaw (C.chosenStripSites j) p).real (C.chosenStripTest ht h j) := by
    obtain ⟨hS,hL,hB⟩ := hCross j
    let d := C.chosenReservoirStrip ht h j
    exact C.val.wiredStripAttachment_probability_of_three_tests ht20 _ d.peak d.center
      d.onBoundary d.peakInColumn d.centerClose d.farPoint d.boxFresh C.finite_inside p h₂ h₃ hS hL hB
  refine (wiredStrip_laplace_le p C.chosenStripSites (C.chosenStripSites_pairwise ht)
    (C.chosenStripTest ht h) (C.chosenStripTest_measurable ht h) hs H hN hdom hPhase).trans ?_
  rw [Fintype.card_fin,Real.exp_le_exp]
  have h0 : 0 ≤ 1-Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  exact mul_le_mul_of_nonpos_left (reservoirStripCount_ge ht h)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (by positivity))

#print axioms characteristic_le_of_actual_strip_trials
end AnnularCandidate
end KiwiLean.R404.Triangular
