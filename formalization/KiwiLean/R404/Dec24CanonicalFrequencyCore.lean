import KiwiLean.R404.TriangularFixedCircuitEq15
import KiwiLean.R404.TriangularOrdinaryRecordRow

/-! Exact fixed-circuit frequency statement, independent of the old Russo strip route. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory
namespace KiwiLean.R404.Triangular
theorem exists_canonical_marginal_frequency {K b c c₁ c₂ c₃ : ℝ}
    (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    ∃ α > 0, ∃ D ≥ 1, ∀ {l : ℕ}, 24000 ≤ l → ∀ (p : Set.Icc (0:ℝ) 1),
      (1/4:ℝ) ≤ (p:ℝ) → (1/4:ℝ) ≤ 1-(p:ℝ) →
      ∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        FixedCircuitEq15Inputs C.recenter p K b c c₁ c₂ c₃ →
        ∀ u, |u| ≤ Real.pi*(l:ℝ)^volumeExponent →
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
            1-α*min (u^2) 1 ∧
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
            recordDecay α D u := by
  obtain ⟨α,hα,D,hD,H⟩ := exists_fixedInterior_eq15 hK hb hc
    (show (0:ℝ) < 1/4 by norm_num) h₁ h₂ h₃
  refine ⟨α,hα,D,hD,?_⟩
  intro l hl p hp hp' center C seed hs hEq u hu
  exact H hl C.recenter hs p hp hp' hEq u hu


#print axioms exists_canonical_marginal_frequency
end KiwiLean.R404.Triangular
