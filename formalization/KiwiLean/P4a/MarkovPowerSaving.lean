import KiwiLean.P4a.GridPowerSaving
import KiwiLean.P4a.PerronWindow
import KiwiLean.P4a.BarrierStart
import KiwiLean.P4a.KilledDensity
import KiwiLean.P4a.PairedMarkov

/-! Discharge both interfaces using the actual stationary state, its
initial scalar mode and its positive killed endpoint densities. The
ordinary and paired states cover the whole open Hurst interval. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal NNReal
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsProbabilityMeasure μ]
    [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S} {g : S → ℝ}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem MarkovState.power_saving (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (F : FBM H) (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ s, ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ Z s)
    (h : InitialMode J h₀ h₁ Z)
    (hdensity : ∀ t > 0, EquivalentL2
      ((μ.restrict (negative g)).prod (μ.restrict (negative g)))
      ((P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)))) :
    PowerSaving (survivalProb F) H := by
  have hd : MeasurableSet (negative g) := measurableSet_lt hg measurable_const
  have hu := negative_nonzero (readout_standard hJ h₀ h₁ (hl 0) hg he)
  obtain ⟨B,_,hc,_,he'⟩ := continuous_output hJ h₀ h₁
  let Y := fun t ω ↦ exp (-(H*t)) * B (exp t) ω
  have hy (s : ℝ) : Y s =ᵐ[P] g ∘ Z s := (he' s).symm.trans (he s)
  have hc' (ω : Ω) : Continuous (fun t ↦ Y t ω) :=
    (by fun_prop : Continuous (fun t ↦ exp (-(H*t)))).mul ((hc ω).comp continuous_exp)
  obtain ⟨T,K,hf,hk,h₂,hp⟩ := hm.perron hs hZ hl hg hy hc' hd hu hdensity
  obtain ⟨w,hw,hw₂,hw₀,hwP,hD,hp'⟩ := h.start hJ hg he pastGrid pastGrid_le pastGrid_zero
    (past_barrier_pos F hJ h₀ h₁ pastGrid pastGrid_le)
  exact hm.grid_power_saving hs hZ hl hg F hJ h₀ h₁ hd hf hk h₂ hp hw hw₂ hw₀ hwP hD hp'

theorem fbm_power_saving (F : FBM H) (h₀ : 0 < H) (h₁ : H < 1) :
    PowerSaving (survivalProb F) H := by
  obtain ⟨Ω,m,P,hP,J,hJ⟩ := Isonormal.exists_family Paired
  rcases le_or_gt H (1/2) with hh|hh
  · obtain ⟨r,hr,he⟩ := ordinary_readout hJ h₀ h₁ hh
    have hl := branch_law hJ driveL
    refine MarkovState.power_saving ((ordinary_predicts (J.comp driveL) h₀ hh).markov hl) (state_stationary hl _) (state_meas _ _)
      (ordinary_marginal hl h₀ hh) hr F hJ h₀ h₁ he
      (ordinary_initial J h₀ h₁ hh) (fun t ht ↦ ?_)
    obtain ⟨j,hj⟩ := grid_end t
    simpa only [zero_add] using
      ordinary_killed hJ h₀ h₁ hh hr he 0 ht (grid t) (grid_mem ht.le) (grid_zero ht.le) hj
  obtain ⟨r,hr,he⟩ := paired_readout hJ h₀ h₁ hh
  refine MarkovState.power_saving (paired_markov hJ h₀ hh h₁) (paired_stationary hJ hh h₁)
    (pairedState_meas J hh h₁) (paired_marginal hJ hh h₁) hr F hJ h₀ h₁ he
    (paired_initial J h₀ h₁ hh) (fun t ht ↦ ?_)
  obtain ⟨j,hj⟩ := grid_end t
  simpa only [zero_add] using
    paired_killed hJ h₀ h₁ hh hr he 0 ht (grid t) (grid_mem ht.le) (grid_zero ht.le) hj

#print axioms MarkovState.power_saving
#print axioms fbm_power_saving
end
end KiwiLean.P4a
