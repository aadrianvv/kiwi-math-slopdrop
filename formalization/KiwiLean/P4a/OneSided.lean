import KiwiLean.P4a.MarkovPowerSaving
import KiwiLean.P4a.PositiveTime
import KiwiLean.P4b.FBMExistence

/-! The one-sided power-saving asymptotic. The constants are selected
before the realization, separately for each H in the whole open interval.
Only continuous time and the original level-one barrier occur here. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real Asymptotics KiwiLean.P4b
open scoped NNReal
noncomputable section

universe u v

theorem same_survival {H : ℝ} (h₀ : 0 < H) (h₁ : H < 1)
    (F : FBM.{u} H) (G : FBM.{v} H) {T : ℝ} (ht : 1 ≤ T) :
    survivalProb F T = survivalProb G T := by
  obtain ⟨Ω,m,P,hP,J,hJ⟩ := Isonormal.exists_family Paired
  rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one ht)]
  exact (survival_grids F hJ h₀ h₁ (log_nonneg ht)).trans
    (survival_grids G hJ h₀ h₁ (log_nonneg ht)).symm

/-- All positive Hurst indices less than one, with common constants
across probability spaces and realizations. -/
theorem one_sided_survival (H : ℝ) (h₀ : 0 < H) (h₁ : H < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ F : FBM.{u} H,
      (fun T ↦ survivalProb F T / (C*T^(-(1-H))) - 1) =O[atTop]
        (fun T : ℝ ↦ T^(-δ)) := by
  obtain ⟨G⟩ := exists_fbm H ⟨h₀,h₁⟩
  obtain ⟨C,δ,hc,hd,he⟩ := fbm_power_saving G h₀ h₁
  refine ⟨C,δ,hc,hd,fun F ↦ he.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  rw [same_survival h₀ h₁ G F ht]

/-- The same result for a centered Gaussian process indexed by [0,∞),
with almost surely continuous paths and the specified covariance. -/
theorem one_sided_continuum (H : ℝ) (h₀ : 0 < H) (h₁ : H < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (X t)) → IsGaussianProcess X P →
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) → (∀ t, ∫ ω, X t ω ∂P = 0) →
        (∀ s t, cov[X s,X t;P] = ((s:ℝ)^(2*H) + (t:ℝ)^(2*H) - |(s:ℝ)-t|^(2*H))/2) →
        (fun T : ℝ ↦ P.real {ω | ∀ t : ℝ≥0, (t:ℝ) ≤ T → X t ω ≤ 1} /
          (C*T^(-(1-H))) - 1) =O[atTop] (fun T : ℝ ↦ T^(-δ)) := by
  obtain ⟨C,δ,hc,hd,he⟩ := one_sided_survival.{u} H h₀ h₁
  refine ⟨C,δ,hc,hd,?_⟩
  intro Ω m P hP X hm hg hpath hz hr
  obtain ⟨F,hF⟩ := positive_time_model (H := H) hm hg hpath hz hr
  simp_rw [hF]
  exact he F

#print axioms same_survival
#print axioms one_sided_survival
#print axioms one_sided_continuum
end
end KiwiLean.P4a
