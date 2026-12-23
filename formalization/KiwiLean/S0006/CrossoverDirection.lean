import KiwiLean.S0006.RadialCone
import KiwiLean.S0006.SamplingTransfer
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Polar separation inside any actual axial body of revolution. The
direction of the transverse component separates from the entire joint
law of axial height and transverse radius, not merely from one moment. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Metric Set
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

noncomputable def axisRadius (p : ℝ × F) : ℝ × ℝ := (p.1,‖p.2‖)

lemma axisRadius_measurable : Measurable (axisRadius : ℝ × F → ℝ × ℝ) := by
  unfold axisRadius
  fun_prop

theorem transverse_direction_factor (A : Set F) (hA : MeasurableSet A)
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    (volume (closedBall (0:F) 1)) *
      ((volume : Measure (ℝ × F)) ((radialDirection ∘ Prod.snd) ⁻¹' A ∩ axisRadius ⁻¹' C)) =
    (volume (radialDirection ⁻¹' A ∩ closedBall (0:F) 1)) *
      ((volume : Measure (ℝ × F)) (axisRadius ⁻¹' C)) := by
  let V := (volume : Measure F) (closedBall 0 1)
  let W := (volume : Measure F) (radialDirection ⁻¹' A ∩ closedBall 0 1)
  let S : Set (ℝ × F) := (radialDirection ∘ Prod.snd) ⁻¹' A ∩ axisRadius ⁻¹' C
  let T : Set (ℝ × F) := axisRadius ⁻¹' C
  have hmS : MeasurableSet S := ((radialDirection_measurable.comp measurable_snd) hA).inter (axisRadius_measurable hC)
  have hmT : MeasurableSet T := axisRadius_measurable hC
  have hsection (z : ℝ) : V * (volume : Measure F) (Prod.mk z ⁻¹' S) =
      W * (volume : Measure F) (Prod.mk z ⁻¹' T) := by
    let B := Prod.mk z ⁻¹' C
    have hmB : MeasurableSet B := measurable_prodMk_left hC
    have he := congrArg (fun μ : Measure ℝ => μ B) (radialCone_measure_factor A hA)
    simp only [Measure.smul_apply,smul_eq_mul] at he
    rw [Measure.map_apply continuous_norm.measurable hmB,
      Measure.map_apply continuous_norm.measurable hmB,
      Measure.restrict_apply (continuous_norm.measurable hmB),inter_comm] at he
    exact he
  change V * ((volume : Measure ℝ).prod (volume : Measure F)) S =
    W * ((volume : Measure ℝ).prod (volume : Measure F)) T
  rw [Measure.prod_apply hmS,Measure.prod_apply hmT,
    ← lintegral_const_mul V (measurable_measure_prodMk_left hmS),
    ← lintegral_const_mul W (measurable_measure_prodMk_left hmT)]
  exact lintegral_congr hsection

theorem axialUniform_direction_factor (A : Set F) (hA : MeasurableSet A)
    (C B : Set (ℝ × ℝ)) (hC : MeasurableSet C) (hB : MeasurableSet B) :
    (volume (closedBall (0:F) 1)) *
      (uniformIn (axisRadius ⁻¹' C)) ((radialDirection ∘ Prod.snd) ⁻¹' A ∩ axisRadius ⁻¹' B) =
    (volume (radialDirection ⁻¹' A ∩ closedBall (0:F) 1)) *
      (uniformIn (axisRadius ⁻¹' C : Set (ℝ × F))) (axisRadius ⁻¹' B) := by
  let V := (volume : Measure F) (closedBall 0 1)
  let W := (volume : Measure F) (radialDirection ⁻¹' A ∩ closedBall 0 1)
  let U := (volume : Measure (ℝ × F)) (axisRadius ⁻¹' C)
  let D := (radialDirection ∘ Prod.snd : ℝ × F → F) ⁻¹' A
  have hD : MeasurableSet D := (radialDirection_measurable.comp measurable_snd) hA
  have HH := transverse_direction_factor A hA (B∩C) (hB.inter hC)
  change V * (volume : Measure (ℝ × F)) (D∩axisRadius⁻¹'(B∩C)) =
      W * (volume : Measure (ℝ × F)) (axisRadius⁻¹'(B∩C)) at HH
  rw [preimage_inter,← inter_assoc] at HH
  change V * (uniformIn (axisRadius⁻¹'C)) (D∩axisRadius⁻¹'B) =
      W * (uniformIn (axisRadius⁻¹'C)) (axisRadius⁻¹'B)
  simp only [uniformIn,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hD.inter (axisRadius_measurable (F:=F) hB)),
    Measure.restrict_apply (axisRadius_measurable (F:=F) hB)]
  change V*(U⁻¹ * _) = W*(U⁻¹ * _)
  rw [show ∀ x y : ℝ≥0∞, V*(x*y)=x*(V*y) by intro x y; ac_rfl,
      show ∀ x y : ℝ≥0∞, W*(x*y)=x*(W*y) by intro x y; ac_rfl,HH]

theorem axialUniform_direction_independent (C : Set (ℝ × ℝ)) (hC : MeasurableSet C)
    [IsProbabilityMeasure (uniformIn (axisRadius ⁻¹' C : Set (ℝ × F)))] :
    IndepFun (radialDirection ∘ Prod.snd : ℝ × F → F) axisRadius
      (uniformIn (axisRadius ⁻¹' C)) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have hh := axialUniform_direction_factor A hA C B hC hB
  have hA' := axialUniform_direction_factor A hA C univ hC MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,mul_one] at hA'
  rw [← hA',mul_assoc] at hh
  have hV : (volume : Measure F) (closedBall 0 1) ≠0 :=
    (measure_closedBall_pos volume 0 (by norm_num)).ne'
  have hV' : (volume : Measure F) (closedBall 0 1) ≠∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact (ENNReal.mul_right_inj hV hV').mp hh

#print axioms transverse_direction_factor
#print axioms axialUniform_direction_independent
end KiwiLean.S0006
