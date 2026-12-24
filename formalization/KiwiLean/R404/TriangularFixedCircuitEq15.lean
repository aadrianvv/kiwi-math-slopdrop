import KiwiLean.R404.TriangularFixedCircuitSmallFrequency
import KiwiLean.R404.TriangularFixedCircuitScaledEnvelope
import KiwiLean.R404.ReservoirTwoRegime
import KiwiLean.R398.OuterFaceCycle

/-! The two literal bounds of (15) for the normalized strict interior
of a fixed circuit. The explicit inputs are ordinary finite
percolation tests and the geometric outermost-envelope property. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

structure FixedCircuitEq15Inputs {l : ℕ} (C : AnnularCandidate 0 l)
    (p : Set.Icc (0:ℝ) 1) (K k c c₁ c₂ c₃ : ℝ) : Prop
    extends FixedCircuitOrdinary C p K k c c₁ c₂ c₃ where
  outer_shield : ∀ z, c ≤ (siteLaw p).real (closedCircuitRSWEvent z l)
  outer_upper : ∀ L : ℕ, 0 < L → L ≤ 3*l →
    (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)
  outer_lower : k*((3*l : ℕ):ℝ)^(-armExponent) ≤
    (siteLaw p).real {ω | ((3*l : ℕ):ℝ≥0∞) ≤ clusterRadius ω}

theorem exists_fixedInterior_eq15 {K k c ε c₁ c₂ c₃ : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) (hε : 0 < ε)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    ∃ a > 0, ∃ D ≥ 1, ∀ {l : ℕ}, 24000 ≤ l → ∀ (C : AnnularCandidate 0 l)
      {seed : Site}, seed ∈ C.boundary → ∀ (p : Set.Icc (0:ℝ) 1),
      ε ≤ (p:ℝ) → ε ≤ 1 - (p:ℝ) →
      FixedCircuitEq15Inputs C p K k c c₁ c₂ c₃ →
      ∀ u : ℝ, |u| ≤ π*(l:ℝ)^volumeExponent →
      let φ := ∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.fixedInteriorCount seed ω) ∂siteLaw p
      ‖φ‖ ≤ 1-a*min (u^2) 1 ∧ ‖φ‖ ≤ D*Real.exp (-a*|u|^(1/volumeExponent)) := by
  obtain ⟨A,hA,u₀,hu₀,hSmall⟩ := exists_fixedInterior_small_frequency hK hk hc
  obtain ⟨B,hB,hLarge⟩ := exists_fixedInterior_scaled_envelope hK hk hc hε h₁ h₂ h₃ hu₀
  obtain ⟨a,ha,D,hD,H⟩ := exists_twoRegime_bound hA hB hu₀ volumeExponent_pos
  refine ⟨a,ha,D,hD,?_⟩
  intro l hl C seed hs p hp hp' hOrd u hu
  let φ (ω : ℝ) : ℂ :=
    ∫ ξ, latticePhase (ω/(l:ℝ)^volumeExponent) (C.fixedInteriorCount seed ξ) ∂siteLaw p
  exact H φ (hSmall (by omega) C hs p hOrd.outer_shield hOrd.outer_upper hOrd.outer_lower)
    (hLarge hl C hs p hp hp' hOrd.toFixedCircuitOrdinary
      (fun _ _ _ _ => AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary simpleOuterFaceBoundary)) u hu

#print axioms exists_fixedInterior_eq15
end KiwiLean.R404.Triangular
