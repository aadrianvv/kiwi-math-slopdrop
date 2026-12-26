import KiwiLean.R033.BrownianHeight

/-! Every Brownian block height has the same exponential moments at every linear rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem blockHeight_exp_sq (F : FBM (1/2)) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℝ}, 0 < q →
      MemLp (fun w => exp (r * blockHeight F q w)) 2 F.μ ∧
      (∫ w, exp (r * blockHeight F q w)^2 ∂F.μ) ≤ B := by
  let _ := (F.block_law 1).isGaussian_map
  obtain ⟨c,cp,hc⟩ := IsGaussian.exists_integrable_exp_sq (F.μ.map (F.block 1))
  let ν := F.μ.map (fun w => ‖F.block 1 w‖)
  let f := fun x : ℝ => exp (r*x)^2
  have fm : Measurable f := by unfold f; fun_prop
  have gc : Integrable (fun x : ℝ => exp (c*x^2)) ν := by
    have m : Measurable (fun x : ℝ => exp (c*x^2)) := by fun_prop
    apply (integrable_map_measure m.aestronglyMeasurable (F.block_measurable 1).norm.aemeasurable).mpr
    exact hc.comp_measurable (F.block_measurable 1)
  have int : Integrable f ν := by
    refine (gc.const_mul (exp (r^2/c))).mono' fm.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp [f]
    rw [abs_of_nonneg (by positivity),←exp_add,←exp_nat_mul,exp_le_exp]
    norm_num
    apply (mul_le_mul_iff_right₀ cp).mp
    field_simp
    nlinarith [sq_nonneg (c*x-r)]
  refine ⟨∫ x, f x ∂ν,integral_nonneg (fun _ => sq_nonneg _),?_⟩
  intro q pos
  have eq : F.μ.map (blockHeight F q) = ν := blockHeight_law F pos
  have me := (blockHeight_meas F q)
  constructor
  · apply (memLp_two_iff_integrable_sq (measurable_const.mul me).exp.aestronglyMeasurable).mpr
    exact (integrable_map_measure fm.aestronglyMeasurable me.aemeasurable).mp (eq.symm ▸ int)
  · rw [←eq,integral_map me.aemeasurable fm.aestronglyMeasurable]

#print axioms blockHeight_exp_sq
end KiwiLean.R033
