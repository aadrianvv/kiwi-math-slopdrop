import KiwiLean.R007.ExactQuarterLayer

/-! No boundary regularity of the limiting distribution is needed to
pass from convergence of the unweighted upper orthants to convergence
after the exponential damping of the slope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal NNReal Topology

theorem raw_slope_mono (θ : ℝ) (n : ℕ) (s d : ℝ) :
    Antitone (fun r => rawOrthant θ n r s d) := by
  intro r t h
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (temperature_pos n).le _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun _ hx => ⟨h.trans hx.1,hx.2⟩

theorem weighted_orthant_convergence {θ : ℝ}
    (conv : ∀ r s d : ℝ, ∃ l : ℝ, Tendsto (fun n => rawOrthant θ n r s d) atTop (𝓝 l))
    (r s d : ℝ) :
    ∃ l : ℝ, Tendsto (fun n => (weightedQuarterLaw θ n).toMeasure.real (lowOrthant r s d))
      atTop (𝓝 l) := by
  choose L limit using conv
  let R := fun t => max r (32 * log t)
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have rm : Measurable R := by unfold R; fun_prop
  refine ⟨∫ t, L (R t) s d ∂μ, ?_⟩
  simp_rw [weighted_orthant_layer]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => L r s d + 1)
  · exact .of_forall fun n => ((raw_slope_mono θ n s d).measurable.comp rm).aestronglyMeasurable
  · filter_upwards [(limit r s d).eventually (gt_mem_nhds (lt_add_one _))] with n hn
    apply ae_of_all
    intro t
    have non : 0 ≤ rawOrthant θ n (R t) s d :=
      mul_nonneg (rpow_nonneg (temperature_pos n).le _) measureReal_nonneg
    rw [Real.norm_of_nonneg non]
    exact (raw_slope_mono θ n s d (le_max_left _ _)).trans hn.le
  · exact integrable_const _
  · exact ae_of_all _ fun t => limit (R t) s d

#print axioms weighted_orthant_convergence
end KiwiLean.R007.BlockFourier.MacroBridge
