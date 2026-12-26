import KiwiLean.R033.IIDPrefactor
import KiwiLean.R033.SechAbsoluteEquivalent

/-! A universal power law with a positive leading constant, for all iid coefficients satisfying the ranked logarithmic moment hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem kac_iid_universal_equivalent :
    ∃ (β : ℝ) (G : PathLaw stationary), β ∈ Icc (1/8:ℝ) (1/4) ∧ HasRate G.samples G.μ β ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ i, Measurable (X i)) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ i, HasLaw (X i) ν μ) →
      Var[id;ν] = 1 → ∀ {γ : ℝ}, 3 < γ → Integrable (momentLoad (fun x : ℝ => x) γ) ν →
      let α := if (∫ x, x ∂ν) = 0 then β*4 else β*2
      ∃ b : ℝ, 0 < b ∧ Tendsto (fun k : ℕ => ((2*k : ℕ) : ℝ)^α *
        μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))}) atTop (𝓝 b) := by
  obtain ⟨G⟩ := path_exists continuous_stationary_reference
  obtain ⟨β,br,rate,pref⟩ := sech_absolute_equivalent G
  refine ⟨β,G,br,rate,?_⟩
  intro Ω _ μ _ X ind mx ν _ iid unit γ hg mom α
  let p := fun k : ℕ => μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))}
  by_cases m0 : (∫ x, x ∂ν) = 0
  · have m2 : (∫ x, x^2 ∂ν) = 1 := by
      rw [variance_eq_integral aemeasurable_id] at unit
      change (∫ x, (x - ∫ y, y ∂ν)^2 ∂ν) = 1 at unit
      simpa only [m0,sub_zero] using unit
    obtain ⟨c,cp,lim⟩ := centered_iid_survival X ind mx ν iid m0 m2 hg mom G
    rw [show α = β * (↑(4:ℕ) : ℝ) by unfold α; rw [ite_eq_left m0]; norm_num]
    exact pref.transfer (p:=p) 4 cp lim
  obtain ⟨c,cp,lim⟩ := nonzero_iid_survival X ind mx ν iid m0 unit hg mom G
  rw [show α = β * (↑(2:ℕ) : ℝ) by unfold α; rw [ite_eq_right m0]; norm_num]
  exact pref.transfer (p:=p) 2 cp lim

#print axioms kac_iid_universal_equivalent
end KiwiLean.R033
