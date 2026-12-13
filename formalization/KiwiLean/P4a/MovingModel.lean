import KiwiLean.P4a.MarkovPowerSaving
import KiwiLean.P4a.TransitionSuper

/-! The two Hurst regimes supply all fixed-window and moving-window
hypotheses on one probability space.  The continuous modification and
the state process are coupled there, not merely equal in law. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory ProbabilityTheory Filter Real
noncomputable section

theorem with_model {H : ℝ} (h₀ : 0 < H) (h₁ : H < 1) {Q : Prop}
    (useModel : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsProbabilityMeasure μ]
      [Add S] [MeasurableAdd₂ S]
      {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {Z : ℝ → Ω → S} {g : S → ℝ} {X : ℝ → Ω → ℝ},
      (∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) →
      MarkovState Z P → StationaryState Z P →
      (∀ t, Measurable (Z t)) → (∀ t, HasLaw (Z t) μ P) → Measurable g →
      (∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] g ∘ Z t) →
      (∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t) →
      (∀ t, Measurable (X t)) → (∀ ω, Continuous (fun t ↦ X t ω)) →
      InitialMode J h₀ h₁ Z →
      (∀ t > 0, EquivalentL2 ((μ.restrict (negative g)).prod (μ.restrict (negative g)))
        ((P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)))) →
      SuperDensity (μ.prod μ) (P.map (fun ω ↦ (Z 0 ω,Z (0+1) ω))) → Q) : Q := by
  obtain ⟨Ω,m,P,hP,J,hJ⟩ := Isonormal.exists_family Paired
  obtain ⟨B,hB,hc,_,he'⟩ := continuous_output hJ h₀ h₁
  let X := fun t ω ↦ exp (-(H*t)) * B (exp t) ω
  have hm (t : ℝ) : Measurable (X t) := measurable_const.mul (hB _)
  have hc' (ω : Ω) : Continuous (fun t ↦ X t ω) :=
    (by fun_prop : Continuous (fun t ↦ exp (-(H*t)))).mul ((hc ω).comp continuous_exp)
  rcases le_or_gt H (1/2) with hh|hh
  · obtain ⟨r,hr,he⟩ := ordinary_readout hJ h₀ h₁ hh
    have hl := branch_law hJ driveL
    refine useModel hJ ((ordinary_predicts (J.comp driveL) h₀ hh).markov hl)
      (state_stationary hl _) (state_meas _ _) (ordinary_marginal hl h₀ hh) hr he he'
      hm hc' (ordinary_initial J h₀ h₁ hh) (fun t ht ↦ ?_) (ordinary_super hl h₀ hh 0 zero_lt_one)
    obtain ⟨j,hj⟩ := grid_end t
    simpa only [zero_add] using
      ordinary_killed hJ h₀ h₁ hh hr he 0 ht (grid t) (grid_mem ht.le) (grid_zero ht.le) hj
  obtain ⟨r,hr,he⟩ := paired_readout hJ h₀ h₁ hh
  refine useModel hJ (paired_markov hJ h₀ hh h₁) (paired_stationary hJ hh h₁)
    (pairedState_meas J hh h₁) (paired_marginal hJ hh h₁) hr he he' hm hc'
    (paired_initial J h₀ h₁ hh) (fun t ht ↦ ?_) (paired_super hJ hh h₁ 0 zero_lt_one)
  obtain ⟨j,hj⟩ := grid_end t
  simpa only [zero_add] using
    paired_killed hJ h₀ h₁ hh hr he 0 ht (grid t) (grid_mem ht.le) (grid_zero ht.le) hj

#print axioms with_model
end
end KiwiLean.P4a.Moving
