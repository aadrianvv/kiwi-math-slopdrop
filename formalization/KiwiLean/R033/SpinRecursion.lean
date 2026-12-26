import KiwiLean.R033.SpinLimit
import KiwiLean.R033.SpinTranslation
import KiwiLean.R033.JumpTail

/-! The Pfaffian recursion for all ordered finite products of signs
of a stationary sech process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem spin_primitive_limit (t : ℝ) :
    Tendsto (fun s => jumpTail (t-s)) atBot (𝓝 0) := by
  have lt := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (spin_sinh_limit t)
  have e : (1:ℝ) - 2/π * (π/2) = 0 := by field_simp; ring
  simpa only [e,jumpTail,Function.comp_def] using (lt.const_mul (2/π)).const_sub 1

theorem spin_primitive_deriv (s t : ℝ) :
    HasDerivAt (fun v => jumpTail (t-v))
      (gaussianPDFReal 0 1 0 * (2 * gaussianPDFReal 0 1 0 * stationary t s)) s := by
  have hd := (jumpTail_deriv (t-s)).comp s ((hasDerivAt_id' s).const_sub t)
  convert hd using 1
  · rfl
  norm_num [gaussianPDFReal,stationary,sechDensity]
  have pc := cosh_pos ((t-s)/2)
  field_simp
  rw [Real.sq_sqrt pi_pos.le,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  ring

variable {ι : Type*} [LinearOrder ι]
theorem spinFirst_identity (G : PathLaw stationary) (I : Finset ι) {t : ι → ℝ}
    (ht : StrictMono t) {s : ℝ} (st : ∀ i ∈ I, s < t i) :
    spinFirst G I t s = ∑ j ∈ I, jumpTail (t j-s) *
      (spinParity I j * spinMoment G (I.erase j) t) := by
  let c := fun j => spinParity I j * spinMoment G (I.erase j) t
  let r := fun v => ∑ j ∈ I, jumpTail (t j-v) * c j
  let D := spinFirst G I t - r
  let U := ⋂ i ∈ I, Iio (t i)
  have op : IsOpen U := isOpen_biInter_finset fun _ _ => isOpen_Iio
  have cp : Convex ℝ U := convex_iInter₂ fun _ _ => convex_Iio _
  have sm : s ∈ U := mem_iInter₂.mpr st
  have hd : ∀ v ∈ U, HasDerivAt D 0 v := by
    intro v vm
    have d := spinFirst_derivative G I (t := t) (s := v) (mem_iInter₂.mp vm)
    rw [spin_column_identity G I ht,Finset.mul_sum] at d
    have e := HasDerivAt.fun_sum (u := I) fun j _ =>
      (spin_primitive_deriv v (t j)).mul_const (c j)
    convert d.sub e using 1
    symm
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold c
    ring
  have lc : Tendsto D atBot (𝓝 (D s)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot s] with v hv
    exact op.is_const_of_deriv_eq_zero cp.isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) sm (mem_iInter₂.mpr fun i hi => hv.trans_lt (st i hi))
  have lr : Tendsto r atBot (𝓝 0) := by
    simpa only [zero_mul,Finset.sum_const_zero,r] using
      tendsto_finsetSum I (fun j _ => (spin_primitive_limit (t j)).mul_const (c j))
  have z : D s = 0 := by
    simpa using tendsto_nhds_unique lc ((spinFirst_limit G I t).sub lr)
  exact sub_eq_zero.mp z

theorem spinMoment_recursion (G : PathLaw stationary) (I : Finset ι) {t : ι → ℝ}
    (ht : StrictMono t) {k : ι} (h : ∀ i ∈ I, k < i) :
    spinMoment G (insert k I) t = ∑ j ∈ I, jumpTail (t j-t k) *
      (spinParity I j * spinMoment G (I.erase j) t) := by
  have kn : k ∉ I := fun m => (h k m).false
  rw [←spinFirst_identity G I ht (fun i hi => ht (h i hi))]
  simp only [spinFirst,spinMoment,spinProd,Finset.prod_insert kn]

#print axioms spinMoment_recursion
end KiwiLean.R033
