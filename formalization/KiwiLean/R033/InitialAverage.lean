import KiwiLean.R033.InitialObservable

/-! Conditional means on accepted sections of an independent initial
sample. Empty sections contribute zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def initialSection (k : ℕ) (A : Set (DyadicWorld F)) (z : DyadicWorld F) :=
  initialReplace k z ⁻¹' A

def initialAverage (W : Measure (DyadicWorld F)) (f : InitialObservable F) (B : Set (DyadicWorld F)) :=
  (∫ x in B, f.read x ∂W) / W.real B

theorem initialSection_meas (k : ℕ) {A : Set (DyadicWorld F)} (ma : MeasurableSet A)
    (z : DyadicWorld F) : MeasurableSet (initialSection k A z) :=
  ((initialReplace_meas F k).comp (measurable_const.prodMk measurable_id)) ma

theorem initialSection_same (k : ℕ) (A : Set (DyadicWorld F)) (z x : DyadicWorld F) :
    initialSection k A (initialReplace k z x) = initialSection k A z := by
  have eq : initialReplace k (initialReplace k z x) = initialReplace k z := by
    funext y i
    by_cases h : i < k <;> simp [initialReplace,h]
  unfold initialSection
  rw [eq]

theorem initialAverage_mem (W : Measure (DyadicWorld F)) [IsFiniteMeasure W]
    (f : InitialObservable F) (B : Set (DyadicWorld F)) : initialAverage W f B ∈ Icc 0 1 := by
  have nn : 0 ≤ ∫ x in B, f.read x ∂W := integral_nonneg (fun x => (f.bounds x).1)
  have le : (∫ x in B, f.read x ∂W) ≤ W.real B := by
    simpa using integral_mono (f.integrable (W.restrict B)) (integrable_const (1:ℝ))
      (fun x => (f.bounds x).2)
  exact ⟨div_nonneg nn measureReal_nonneg,div_le_one_of_le₀ le measureReal_nonneg⟩

theorem initialAverage_mul (W : Measure (DyadicWorld F)) [IsFiniteMeasure W]
    (f : InitialObservable F) (B : Set (DyadicWorld F)) :
    W.real B * initialAverage W f B = ∫ x in B, f.read x ∂W := by
  by_cases h : W B = 0
  · rw [measureReal_def,h,ENNReal.toReal_zero,zero_mul,Measure.restrict_eq_zero.mpr h,
      integral_zero_measure]
  exact mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top W B⟩)

theorem initialAverage_meas (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (f : InitialObservable F) (k : ℕ) {A : Set (DyadicWorld F)} (ma : MeasurableSet A) :
    Measurable (fun z => initialAverage W f (initialSection k A z)) := by
  have H (g : DyadicWorld F → ℝ) (mg : Measurable g) :
      Measurable (fun z => ∫ x in initialSection k A z, g x ∂W) := by
    simp_rw [←integral_indicator (initialSection_meas k ma _)]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact ((mg.comp measurable_snd).indicator ((initialReplace_meas F k) ma)).stronglyMeasurable
  have m := H (fun _ => 1) measurable_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at m
  exact (H f.read f.meas).div m

#print axioms initialAverage_meas
end KiwiLean.R033
