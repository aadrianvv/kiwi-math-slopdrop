import KiwiLean.R033.SublinearDoubling

/-! Stationary doubling reduces existence of the prefactor to convergence at a single join. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem sech_prefactor_of_doubling (G : PathLaw stationary) {β : ℝ}
    (rate : HasRate G.samples G.μ β) {c : ℝ} (cp : 0 < c)
    (join : Tendsto (fun t => survival G.samples G.μ (2*t) /
      survival G.samples G.μ t ^ 2) atTop (𝓝 c)) : SechPrefactor G β := by
  let p := survival G.samples G.μ
  let f := fun t => log (p t) + β*t + log c
  have sm : Tendsto (fun t => f t / t) atTop (𝓝 0) := by
    have d : Tendsto (fun t => log c/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have lim := (rate.2.neg.add_const β).add d
    rw [neg_add_cancel,zero_add] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t tp
    unfold f p
    field_simp
  have diff : Tendsto (fun t => f (2*t) - 2*f t) atTop (𝓝 0) := by
    have lim := (join.log cp.ne').sub_const (log c)
    rw [sub_self] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t tp
    have a := sech_survival_pos G tp.le
    have b := sech_survival_pos G (show 0 ≤ 2*t by positivity)
    rw [log_div b.ne' (pow_pos a _).ne',log_pow]
    unfold f p
    push_cast
    ring
  have tend := (sublinear_doubling sm diff).sub_const (log c)
  refine ⟨exp (0-log c),exp_pos _,(Real.continuous_exp.continuousAt.tendsto.comp tend).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t tp
  simp only [Function.comp_apply,f,add_sub_cancel_right,exp_add,p,exp_log (sech_survival_pos G tp.le)]
  exact mul_comm ..

#print axioms sech_prefactor_of_doubling
end KiwiLean.R033
