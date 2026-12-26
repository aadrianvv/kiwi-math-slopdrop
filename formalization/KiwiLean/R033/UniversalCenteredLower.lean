import KiwiLean.R033.IIDCenteredLower
import KiwiLean.R033.SechBrownianQuarter

/-! A concrete uniform lower exponent for every centered law under
the ranked moment hypothesis, with the same persistence rate throughout. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem universal_centered_lower :
    ∃ (β : ℝ) (G : PathLaw stationary), β ∈ Icc (1/8:ℝ) (1/4) ∧ HasRate G.samples G.μ β ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ i, Measurable (X i)) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ i, HasLaw (X i) ν μ) →
      (∫ x, x ∂ν) = 0 → (∫ x, x^2 ∂ν) = 1 →
      ∀ {γ : ℝ}, 3 < γ → Integrable (momentLoad (fun x : ℝ => x) γ) ν →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
        (n:ℝ)^(-(1+ε)) ≤ (n:ℝ)^(-(4*β+ε)) ∧
        (n:ℝ)^(-(4*β+ε)) ≤ μ.real {ω | Avoid (kac (n+1) (fun j => X j ω))} := by
  obtain ⟨G⟩ := path_exists continuous_stationary_reference
  obtain ⟨β,br,rate⟩ := sech_rate_bracket G
  refine ⟨β,G,br,rate,?_⟩
  intro Ω _ μ _ X ind mx ν _ iid m0 m2 γ hg mom ε ep
  have H : MemLp (fun x : ℝ => x) 2 ν := by
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    by_contra fail
    have e : (∫ x, x^2 ∂ν) = 0 := integral_undef fail
    exact zero_ne_one (e.symm.trans m2)
  filter_upwards [iid_centered_lower X ind mx ν iid H m0 m2 hg mom G rate ep,
    eventually_ge_atTop 1] with n hn h1
  intro even
  exact ⟨rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith [br.2]),hn even⟩

#print axioms universal_centered_lower
end KiwiLean.R033
