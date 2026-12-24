import KiwiLean.P4b.QuarterIncrements

/-! Compact-path laws of centered continuous Gaussian processes are determined
by their evaluation covariances. No nonsingularity is assumed. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

private theorem finite_law {X Y : Ω → (ι → ℝ)}
    (hx : HasGaussianLaw X μ) (hy : HasGaussianLaw Y μ)
    (hxm : ∀ i, ∫ ω, X ω i ∂μ = 0) (hym : ∀ i, ∫ ω, Y ω i ∂μ = 0)
    (hc : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j; μ] =
      cov[fun ω ↦ Y ω i,fun ω ↦ Y ω j; μ]) :
    μ.map X = μ.map Y := by
  let := hx.isProbabilityMeasure
  let e := (EuclideanSpace.equiv ι ℝ).symm
  have he (f : Ω → (ι → ℝ)) (hf : HasGaussianLaw f μ) (hm : ∀ i, ∫ ω, f ω i ∂μ = 0) :
      ∫ x, x ∂μ.map (fun ω ↦ e (f ω)) = 0 := by
    have hg := hf.map_equiv_fun e
    have hh : ∫ ω, f ω ∂μ = 0 := by
      ext i
      have hi (j) : Integrable (fun ω ↦ f ω j) μ := (hf.map_fun (.proj j)).integrable
      rw [eval_integral hi]
      exact hm i
    rw [integral_map hg.aemeasurable (by fun_prop)]
    change ∫ ω, e.toContinuousLinearMap (f ω) ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hf.integrable,hh,map_zero]
  have hl : μ.map (fun ω ↦ e (X ω)) = μ.map (fun ω ↦ e (Y ω)) := by
    let := (hx.map_equiv_fun e).isGaussian_map
    let := (hy.map_equiv_fun e).isGaussian_map
    apply IsGaussian.ext
    · exact (he X hx hxm).trans (he Y hy hym).symm
    ext x y
    have hu := covarianceBilin_apply_pi (X := fun i ω ↦ X ω i)
      (fun i ↦ (hx.map_fun (.proj i)).memLp_two) x y
    have hv := covarianceBilin_apply_pi (X := fun i ω ↦ Y ω i)
      (fun i ↦ (hy.map_fun (.proj i)).memLp_two) x y
    simp only [hc] at hu
    exact hu.trans hv.symm
  have hu := congrArg (Measure.map e.symm) hl
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hx.map_equiv_fun e).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hy.map_equiv_fun e).aemeasurable] at hu
  simpa only [Function.comp_def,e.symm_apply_apply] using hu

theorem path_law {X Y : Ω → C(I, ℝ)}
    (hx : IsGaussianProcess (fun i ω ↦ X ω i) μ)
    (hy : IsGaussianProcess (fun i ω ↦ Y ω i) μ)
    (hX : Measurable X) (hY : Measurable Y)
    (hxm : ∀ i, ∫ ω, X ω i ∂μ = 0) (hym : ∀ i, ∫ ω, Y ω i ∂μ = 0)
    (hc : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j; μ] =
      cov[fun ω ↦ Y ω i,fun ω ↦ Y ω j; μ]) :
    μ.map X = μ.map Y := by
  let := hx.isProbabilityMeasure
  have hmX : Measurable (fun ω i ↦ X ω i) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval i).comp hX
  have hmY : Measurable (fun ω i ↦ Y ω i) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval i).comp hY
  have he : μ.map (fun ω i ↦ X ω i) = μ.map (fun ω i ↦ Y ω i) := by
    refine (map_eq_iff_forall_finset_map_restrict_eq (X := fun i ω ↦ X ω i)
      (Y := fun i ω ↦ Y ω i) hmX.aemeasurable hmY.aemeasurable).mpr ?_
    intro J
    exact finite_law (hx.hasGaussianLaw J) (hy.hasGaussianLaw J)
      (fun i ↦ hxm i) (fun i ↦ hym i) (fun i j ↦ hc i j)
  ext S hS
  rw [Measure.map_apply hX hS,Measure.map_apply hY hS]
  obtain ⟨V,hV,rfl⟩ := KiwiLean.P4b.FBM.path_set hS
  have hv := congrArg (fun P : Measure (I → ℝ) ↦ P V) he
  rw [Measure.map_apply hmX hV,Measure.map_apply hmY hV] at hv
  exact hv

#print axioms path_law
end
end KiwiLean.P4a.Molchan
