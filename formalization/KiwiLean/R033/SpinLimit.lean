import KiwiLean.R033.SpinEarliest

/-! A spin sent to minus infinity decorrelates from every fixed finite
product. The scalar split gives a direct coupling, with no mixing theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem standard_spin_zero : (∫ x, spin x ∂gaussianReal 0 1) = 0 := by
  have a : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (Measure.ae_ne _ _)
  have he : (∫ x, spin (-x) ∂gaussianReal 0 1) = ∫ x, spin x ∂gaussianReal 0 1 := by
    rw [←integral_map (f := spin) (φ := fun x : ℝ => -x) (by fun_prop)
      measurable_spin.aestronglyMeasurable,gaussianReal_map_neg,neg_zero]
  have en : (∫ x, spin (-x) ∂gaussianReal 0 1) = ∫ x, -spin x ∂gaussianReal 0 1 :=
    integral_congr_ae (a.mono (fun _ h => spin_neg h))
  rw [en,integral_neg] at he
  linarith

theorem spin_sinh_limit (t : ℝ) :
    Tendsto (fun s => sinh ((t-s)/2)) atBot atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_le_atBot t,eventually_le_atBot (t-4*A)] with s hst hsa
  rw [Real.sinh_eq]
  have h : exp (-((t-s)/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [Real.add_one_le_exp ((t-s)/2)]

theorem spin_lift_limit (G : PathLaw stationary) (z : G.Ω × ℝ) (t : ℝ)
    (xn : G.X t z.1 ≠ 0) :
    Tendsto (fun s => spin (sechLift G s z t)) atBot (𝓝 (spin (G.X t z.1))) := by
  have lt : Tendsto (fun s => G.X t z.1 + (sinh ((t-s)/2))⁻¹*z.2) atBot
      (𝓝 (G.X t z.1)) := by
    simpa using (((spin_sinh_limit t).inv_tendsto_atTop).mul_const z.2).const_add (G.X t z.1)
  apply (spin_tendsto xn lt).congr'
  filter_upwards [eventually_lt_atBot t] with s h
  refine (spin_pos_mul (sech_arg_pos h) _).symm.trans ?_
  rw [sechLift_apply]
  apply congrArg spin
  have n : 0 < sinh ((t-s)/2) := sinh_pos_iff.mpr (by linarith)
  rw [arg,tanh_eq_sinh_div_cosh,stationary]
  field_simp

theorem spinFirst_limit {ι : Type*} (G : PathLaw stationary) (I : Finset ι) (t : ι → ℝ) :
    Tendsto (spinFirst G I t) atBot (𝓝 0) := by
  let Q := G.μ.prod (gaussianReal 0 1)
  let a := fun y : C(ℝ,ℝ) => spinProd I (fun i => y (t i))
  have ma : Measurable a := measurable_spinProd I fun i => ContinuousMap.measurable_eval _
  let f := fun s (z : G.Ω × ℝ) => a (sechLift G s z) * spin z.2
  let b := fun w => spinProd I (fun i => G.X (t i) w)
  let F := fun z : G.Ω × ℝ => b z.1 * spin z.2
  have e : spinFirst G I t = fun s => ∫ z, f s z ∂Q := by
    funext s
    have m : Measurable (fun y : C(ℝ,ℝ) => spin (y s) * a y) :=
      (measurable_spin.comp (ContinuousMap.measurable_eval _)).mul ma
    refine (sechLift_integral G s m).trans ?_
    unfold f Q
    simp_rw [sechLift_self,mul_comm (spin _)]
  have l : ∀ᵐ z ∂Q, Tendsto (fun s => f s z) atBot (𝓝 (F z)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := gaussianReal 0 1)).ae
      (sech_nonzero_finset G I t)] with z hz
    exact (tendsto_finsetProd I (fun i hi => spin_lift_limit G z (t i) (hz i hi))).mul_const _
  have mf : ∀ s, Measurable (f s) := fun s =>
    (ma.comp (sechLift_preserving G s).measurable).mul (measurable_spin.comp measurable_snd)
  have fb : ∀ s, ∀ᵐ z ∂Q, ‖f s z‖ ≤ 1 :=
    fun s => ae_of_all _ fun z => by simp [f,a]
  have lt := tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall (fun s => (mf s).aestronglyMeasurable)) (Eventually.of_forall fb)
    (integrable_const _) l
  have ez : (∫ z, F z ∂Q) = 0 := by
    unfold F Q
    rw [integral_prod_mul b spin,standard_spin_zero,mul_zero]
  rw [e]
  rwa [ez] at lt

#print axioms spinFirst_limit
end KiwiLean.R033
