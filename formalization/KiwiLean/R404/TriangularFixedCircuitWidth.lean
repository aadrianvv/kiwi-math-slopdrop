import KiwiLean.R404.TriangularAnnularPhaseGap
import KiwiLean.R404.TriangularFixedCircuitPhase

/-! FISHER §7(iii): exponential damping in the literal outer-circuit
radius divided by reciprocal phase width. Both moderate and high
frequencies use the actual single-reservoir law. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem exists_fixedCircuit_width_bound
    {K k c ε α : ℝ} {t₀ : ℕ}
    (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) (hε : 0 < ε) (hα : 0 < α)
    (ht₀ : 20 ≤ t₀) (hαπ : α^volumeExponent ≤ π)
    (hαhi : fisherModerateUpper K k * α^volumeExponent ≤ π)
    (hαlo : fisherModerateLower k * (α/2)^volumeExponent ≤ π) :
    ∃ κ > 0, ∀ {θ : ℝ}, θ ≠ 0 → |θ| ≤ π →
      let t := fisherWidth α t₀ θ
      ∀ {l : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)
        (henv : ∀ j : Fin (reservoirStripCount l t),
          AnnularCandidate.ExteriorEnvelope (C.forcedStripCenter ht h j) t)
        {seed : Site} (hs : seed ∈ C.boundary)
        (p : Set.Icc (0:ℝ) 1), ε ≤ (p:ℝ) → ε ≤ 1 - (p:ℝ) →
        (∀ z, c ≤ (siteLaw p).real (closedCircuitRSWEvent z t)) →
        (∀ L : ℕ, 0 < L → L ≤ 3*t →
          (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) →
        k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
          (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} →
        ∀ {c₁ c₂ c₃ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
        (∀ j : Fin (reservoirStripCount l t),
          let d := C.chosenReservoirStrip ht h j
          let S := stripTrialDomain t (reservoirStripCenter j) d.peak
          c₁ ≤ (colorsOnLaw S p).real (smallCircuitTrial S d.center t) ∧
          c₂ ≤ (colorsOnLaw S p).real (largeCircuitTrial S d.peak t) ∧
          c₃ ≤ (colorsOnLaw S p).real (bridgeWalkTrial S d.peak d.center t)) →
        let X := C.fixedCircuitSelection ht h henv hs
        ‖shellCharacteristic (measuredShellMass (siteLaw p) Set.univ X.volume) θ‖ ≤
          Real.exp (-(1 - Real.exp (-κ)) * (c₁*c₂*c₃) * ((l:ℝ)/(1200*(t:ℝ)))) := by
  obtain ⟨κ,hκ,hgap⟩ :=
    exists_uniform_annular_phase_gap hK hk hc hε hα ht₀ hαπ hαhi hαlo
  refine ⟨κ,hκ,?_⟩
  intro θ hθ hθπ t l C ht h henv seed hs p hp hp' hRSW hUpper hLower c₁ c₂ c₃ h₁ h₂ h₃ hCross X
  have ht20 : 20 ≤ t := ht₀.trans (fisherWidth_ge_base hθ hα (by omega))
  have hTest (j : Fin (reservoirStripCount l t)) :
      c₁*c₂*c₃ ≤ (colorsOnLaw (C.chosenStripSites j) p).real (C.chosenStripTest ht h j) := by
    obtain ⟨hS,hL,hB⟩ := hCross j
    let d := C.chosenReservoirStrip ht h j
    exact C.val.wiredStripAttachment_probability_of_three_tests ht20 _ d.peak d.center
      d.onBoundary d.peakInColumn d.centerClose d.farPoint d.boxFresh C.finite_inside p h₂ h₃ hS hL hB
  have hMarginal (q : X.Code) (_hm : siteLaw p (X.record q) ≠ 0) (i : Fin (X.count q)) :
      ‖∫ k, latticePhase θ k ∂((X.layoutOf q).wiredMassLaw (X.activeIndex q i) p)‖ ≤
        Real.exp (-κ) := by
    let j := X.activeIndex q i
    let D := C.forcePickedCandidate ht h q.1 j
    exact hgap hθ hθπ (X.layoutOf q) j D rfl rfl p hp hp' (hRSW _) hUpper hLower
  refine (C.fixedCircuit_characteristic_le ht h henv hs p θ hκ.le hTest hMarginal).trans ?_
  rw [Real.exp_le_exp]
  have h₀ : 0 ≤ 1 - Real.exp (-κ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  exact mul_le_mul_of_nonpos_left (reservoirStripCount_ge ht h)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀) (by positivity))

#print axioms exists_fixedCircuit_width_bound
end KiwiLean.R404.Triangular
