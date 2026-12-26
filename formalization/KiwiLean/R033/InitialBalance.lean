import KiwiLean.R033.InitialAverage

/-! The exact one-step refresh identity on the original dyadic world,
using only independent blocks, including the case of null sections. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialReplace_integral (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (k : ℕ) {A : Set (DyadicWorld F)} (ma : MeasurableSet A)
    {g : DyadicWorld F → ℝ} (mg : Measurable g) (ig : Integrable g W) :
    (∫ z in A, g z ∂W) = ∫ z, ∫ x in initialSection k A z, g (initialReplace k z x) ∂W ∂W := by
  let R := Function.uncurry (initialReplace (F:=F) k)
  have pres : MeasurePreserving R (W.prod W) W := initialReplace_preserving W ind k
  have int : Integrable (A.indicator g ∘ R) (W.prod W) :=
    pres.hasLaw.integrable_comp (ig.indicator ma)
  rw [←integral_indicator ma,←pres.hasLaw.integral_comp (mg.indicator ma).aestronglyMeasurable]
  refine (integral_prod (A.indicator g ∘ R) int).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [←integral_indicator (initialSection_meas k ma _)]
  rfl

theorem initialAverage_balance (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (f : InitialObservable F) {k : ℕ} (h : f.length ≤ k)
    {A : Set (DyadicWorld F)} (ma : MeasurableSet A) :
    let V := ProbabilityTheory.cond W A
    (∫ z, f.read z ∂V) = ∫ z, initialAverage W f (initialSection k A z) ∂V := by
  intro V
  let g := fun z => initialAverage W f (initialSection k A z)
  have mg : Measurable g := initialAverage_meas W f k ma
  have ig : Integrable g W := (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun z => by
      have b : g z ∈ Icc 0 1 := initialAverage_mem W f _
      rw [Real.norm_eq_abs,abs_of_nonneg b.1]
      exact b.2)
  change (∫ z, f.read z ∂V) = ∫ z, g z ∂V
  unfold V ProbabilityTheory.cond
  rw [integral_smul_measure,integral_smul_measure,initialReplace_integral W ind k ma f.meas
    (f.integrable W),initialReplace_integral W ind k ma mg ig]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [f.replace h,g,initialSection_same,setIntegral_const,smul_eq_mul,initialAverage_mul]

#print axioms initialAverage_balance
end KiwiLean.R033
