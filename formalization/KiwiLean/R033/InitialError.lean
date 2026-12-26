import KiwiLean.R033.InitialStability

/-! Transfer a finite test on refreshed samples to an approximation of the section average. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialAverage_error (W V : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    [IsProbabilityMeasure V] (f : InitialObservable F) (k : ℕ)
    {A D U : Set (DyadicWorld F)} (ma : MeasurableSet A) (md : MeasurableSet D)
    (mu : MeasurableSet U) {κ : ℝ} (kp : 0 < κ)
    (floor : ∀ z ∈ U, κ ≤ W.real (initialSection k A z)) :
    let R := Function.uncurry (initialReplace (F:=F) k)
    (∫ z, |initialAverage W f (initialSection k A z) -
      initialAverage W f (initialSection k D z)| ∂V) ≤
      V.real Uᶜ + κ⁻¹ * (V.prod W).real (R ⁻¹' (A ∆ D)) := by
  intro R
  let T := R ⁻¹' (A ∆ D)
  let g := T.indicator (fun _ => (1:ℝ))
  have mt : MeasurableSet T := initialReplace_meas F k (ma.symmDiff md)
  have ig : Integrable g (V.prod W) := (integrable_const _).indicator mt
  have eq : (V.prod W).real T = ∫ z, ∫ x, g (z,x) ∂W ∂V :=
    (integral_indicator_one mt).symm.trans (integral_prod g ig)
  let e := fun z => |initialAverage W f (initialSection k A z) -
      initialAverage W f (initialSection k D z)|
  have bound (z) : e z ≤ 1 := by
    have a := initialAverage_mem W f (initialSection k A z)
    have b := initialAverage_mem W f (initialSection k D z)
    exact abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  have me : Measurable e := by
    simp only [e,←Real.norm_eq_abs]
    exact ((initialAverage_meas W f k ma).sub (initialAverage_meas W f k md)).norm
  have ie : Integrable e V := (integrable_const (1:ℝ)).mono' me.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]; exact bound z)
  have ih := ig.integral_prod_left.const_mul κ⁻¹
  have iu : Integrable (Uᶜ.indicator (1 : DyadicWorld F → ℝ)) V :=
    (integrable_const (1:ℝ)).indicator mu.compl
  rw [←integral_indicator_one mu.compl,eq,←integral_const_mul,
    ←integral_add iu ih]
  apply integral_mono ie (iu.add ih)
  intro z
  have sec : (∫ x, g (z,x) ∂W) =
      W.real (initialSection k A z ∆ initialSection k D z) := by
    exact integral_indicator_one ((initialSection_meas k ma z).symmDiff (initialSection_meas k md z))
  simp only [Pi.add_apply,sec]
  by_cases hz : z ∈ U
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hz),zero_add,le_inv_mul_iff₀ kp]
    exact (mul_le_mul_of_nonneg_right (floor z hz) (abs_nonneg _)).trans
      (initialAverage_stability W f (initialSection_meas k ma z) (initialSection_meas k md z))
  rw [indicator_of_mem (mem_compl hz)]
  exact (bound z).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr kp.le) measureReal_nonneg))

#print axioms initialAverage_error
end KiwiLean.R033
