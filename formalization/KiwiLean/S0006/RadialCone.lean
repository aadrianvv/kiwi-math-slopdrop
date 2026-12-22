import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Exact polar separation without assuming a spherical Haar law:
Lebesgue radial pushforward of a direction cone factors into its angular
mass and the unrestricted radial measure. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
set_option linter.unusedSectionVars false

noncomputable def radialDirection (x : E) : E := (‖x‖⁻¹:ℝ) • x

lemma radialDirection_measurable : Measurable (radialDirection : E → E) := by
  unfold radialDirection
  fun_prop

lemma radialDirection_smul (t : ℝ) (ht : 0<t) (x : E) :
    radialDirection (t • x) = radialDirection x := by
  by_cases hx : x=0
  · simp [hx,radialDirection]
  have hnorm := norm_ne_zero_iff.mpr hx
  rw [radialDirection, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, radialDirection]
  congr 1
  field_simp [ht.ne',hnorm]

lemma radialCone_ball_scale (A : Set E) (r : ℝ) (hr : 0<r) :
    r • (radialDirection ⁻¹' A ∩ closedBall (0:E) 1) =
      radialDirection ⁻¹' A ∩ closedBall (0:E) r := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hb⟩,rfl⟩
    refine ⟨?_,?_⟩
    · simpa only [mem_preimage,radialDirection_smul r hr] using hy
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (by simpa only [mem_closedBall,dist_zero_right] using hb)
  · rintro ⟨hx,hb⟩
    refine ⟨r⁻¹ • x,⟨?_,?_⟩,?_⟩
    · simpa only [mem_preimage,radialDirection_smul (r⁻¹) (inv_pos.mpr hr)] using hx
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      have hh : ‖x‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hb
      calc
        r⁻¹*‖x‖ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · change r • (r⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

lemma radialCone_volume (A : Set E) (r : ℝ) (hr : 0<r) :
    (volume : Measure E) (radialDirection ⁻¹' A ∩ closedBall (0:E) r) =
      ENNReal.ofReal (r^Module.finrank ℝ E) * volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1) := by
  rw [←radialCone_ball_scale A r hr,addHaar_smul_of_nonneg _ hr.le]

lemma radialCone_norm_Iic (A : Set E) (_hA : MeasurableSet A) (r : ℝ) :
    ((volume : Measure E).restrict (radialDirection ⁻¹' A)).map norm (Iic r) =
      ENNReal.ofReal ((max r 0)^Module.finrank ℝ E)* volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1) := by
  have hmap : Measurable (norm : E → ℝ) := continuous_norm.measurable
  rw [Measure.map_apply hmap measurableSet_Iic,Measure.restrict_apply (hmap measurableSet_Iic)]
  by_cases hr : 0<r
  · rw [max_eq_left hr.le]
    have he : norm ⁻¹' Iic r = closedBall (0:E) r := by ext x; simp [mem_closedBall,dist_zero_right]
    rw [he,inter_comm,radialCone_volume A r hr]
  · have hr' : r≤0 := le_of_not_gt hr
    rw [max_eq_right hr',zero_pow (Module.finrank_pos.ne'),ENNReal.ofReal_zero,zero_mul]
    apply measure_mono_null (t := ({0}:Set E)) _ (by simp)
    intro x hx
    have hh : ‖x‖≤r := hx.1
    have he : ‖x‖=0 := le_antisymm (hh.trans hr') (norm_nonneg _)
    simpa using norm_eq_zero.mp he

/-- All norm integrals over a direction cone differ by a fixed scalar
independently of the radial test, even without introducing sphere measure.
Cross-multiplied form avoids division or infinity ambiguities. -/
theorem radialCone_measure_factor (A : Set E) (hA : MeasurableSet A) :
    (volume (closedBall (0:E) 1)) • (((volume : Measure E).restrict (radialDirection ⁻¹' A)).map norm) =
    (volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1)) • ((volume : Measure E).map norm) := by
  let V := volume (closedBall (0:E) 1)
  let W := volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1)
  have hV : V≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hW : W≠∞ := ne_top_of_le_ne_top hV (measure_mono inter_subset_right)
  have hcone (r : ℝ) := radialCone_norm_Iic A hA r
  have hall (r : ℝ) : ((volume : Measure E).map norm) (Iic r) =
      ENNReal.ofReal ((max r 0)^Module.finrank ℝ E)*V := by
    simpa [V] using radialCone_norm_Iic (univ : Set E) MeasurableSet.univ r
  have hIic (r : ℝ) :
      (V • (((volume : Measure E).restrict (radialDirection ⁻¹' A)).map norm)) (Iic r) =
      (W • ((volume : Measure E).map norm)) (Iic r) := by
    simp only [Measure.smul_apply,smul_eq_mul,hcone,hall]
    change V*(ENNReal.ofReal ((max r 0)^Module.finrank ℝ E)*W)=W*(ENNReal.ofReal ((max r 0)^Module.finrank ℝ E)*V)
    ac_rfl
  have hfin (r : ℝ) :
      (V • (((volume : Measure E).restrict (radialDirection ⁻¹' A)).map norm)) (Iic r) ≠∞ := by
    simp only [Measure.smul_apply,smul_eq_mul,hcone]
    finiteness
  change V • _ = W • _
  apply Measure.ext_of_Ioc'
  · intro a b hab
    exact ne_top_of_le_ne_top (hfin b) (measure_mono Ioc_subset_Iic_self)
  · intro a b hab
    rw [← Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,
      measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,hIic a,hIic b]
    · rw [←hIic a]; exact hfin a
    · exact hfin a

#print axioms radialCone_measure_factor
end KiwiLean.S0006
