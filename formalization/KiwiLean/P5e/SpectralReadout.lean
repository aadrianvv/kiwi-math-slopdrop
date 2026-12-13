import KiwiLean.P5e.SpectralLocal
import KiwiLean.P5e.SpectralEqui
import KiwiLean.P5e.SpectralCompact

/-! Compact operators here act on continuous functions on the closed
unit ball. Evaluation, angular average and ball mass are continuous
linear readouts. Outside the ball a representative is set to its value
at zero, preserving measurability and vanishing on the cone. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology Classical
noncomputable section

abbrev Disk (E : Type*) [NormedAddCommGroup E] := closedBall (0:E) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def keep (x : E) : Disk E :=
  ⟨if x ∈ Disk E then x else 0,by
    split
    · assumption
    · exact mem_closedBall_self zero_le_one⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem keep_eq {x : E} (hx : x ∈ Disk E) : (keep x).val = x := ite_eq_left hx

def half (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    C(↥(Disk E),↥(Disk E)) where
  toFun x := ⟨(2:ℝ)⁻¹ • x.val,by
    have hh := mem_closedBall.mp x.property
    rw [dist_zero_right] at hh
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith⟩
  continuous_toFun := by fun_prop

def shrinkOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    C(↥(Disk E),ℝ) →L[ℝ] C(↥(Disk E),ℝ) :=
  ContinuousMap.compCLM ℝ ℝ (half E)

def read (H : C(↥(Disk E),ℝ)) (x : E) := H (keep x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem read_eq (H : C(↥(Disk E),ℝ)) {x : E} (hx : x ∈ Disk E) :
    read H x = H ⟨x,hx⟩ := congrArg H (Subtype.ext (keep_eq hx))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem read_cont (H : C(↥(Disk E),ℝ)) : ContinuousOn (read H) (Disk E) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Disk E).domRestrict (read H) = ⇑H := by
    funext x
    exact read_eq H x.property
  rw [he]
  exact H.continuous

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem keep_meas : Measurable (keep (E := E)) :=
  (Measurable.ite measurableSet_closedBall measurable_id measurable_const).subtype_mk

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem read_meas (H : C(↥(Disk E),ℝ)) : Measurable (read H) :=
  H.continuous.measurable.comp keep_meas

def test {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → E} (hg : Measurable g) : C(↥(Disk E),ℝ) →L[ℝ] ℝ := by
  have hi (H : C(↥(Disk E),ℝ)) : Integrable (fun x ↦ read H (g x)) μ := by
    refine (integrable_const ‖H‖).mono' ((read_meas H).comp hg).aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ H.norm_coe_le_norm _
  let L : C(↥(Disk E),ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun H ↦ ∫ x, read H (g x) ∂μ
      map_add' := fun H G ↦ integral_add (hi H) (hi G)
      map_smul' := fun c H ↦ integral_smul c (fun x ↦ read H (g x)) }
  refine L.mkContinuous (μ.real univ) (fun H ↦ ?_)
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const
    (f := fun x ↦ read H (g x)) (ae_of_all _ fun x ↦ H.norm_coe_le_norm _)

def ballMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    C(↥(Disk E),ℝ) →L[ℝ] ℝ :=
  let : IsFiniteMeasure (volume.restrict (ball (0:E) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  test (volume.restrict (ball (0:E) 1)) measurable_id

theorem mass_of (H : C(↥(Disk E),ℝ)) {f : E → ℝ} (hf : ∀ x : Disk E, H x = f x.val) :
    ballMass E H = ∫ x in ball (0:E) 1, f x := by
  change (∫ x in ball (0:E) 1, read H x) = _
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  rw [read_eq H (ball_subset_closedBall hx),hf]

theorem test_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → E} (hg : Measurable g) (H : C(↥(Disk E),ℝ)) :
    test μ hg H = ∫ x, read H (g x) ∂μ := rfl

#print axioms mass_of
#print axioms test
end
end KiwiLean.P5e.Cone.Caps
