# Unverified crossover source checkpoint

These Lean drafts are **not verified** and not imported by the library. They preserve work to resume after a reset. Promote to `.lean` only after compiling strictly with the pinned toolchain and checking endpoint axioms.

## RadialCone.lean

```lean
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

```

## RadialDensity.lean

```lean
import KiwiLean.S0006.RadialCone
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-! Any actual radial probability density over Euclidean volume has the
same direction law as the uniform unit-ball measure, independent of radius. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Metric Set
open scoped ENNReal
set_option linter.unusedSectionVars false

lemma map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} (hg : Measurable g)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs,withDensity_apply _ (hg hs),withDensity_apply _ hs]
  rw [Measure.restrict_map hg hs,lintegral_map hf hg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem radialDensity_rect_factor (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (A : Set E) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B) :
    (volume (closedBall (0:E) 1)) *
      ((volume : Measure E).withDensity (f ∘ norm)) (radialDirection ⁻¹' A ∩ norm ⁻¹' B) =
    (volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1)) *
      ((volume : Measure E).withDensity (f ∘ norm)) (norm ⁻¹' B) := by
  have H := congrArg (fun μ : Measure ℝ => μ.withDensity f) (radialCone_measure_factor A hA)
  simp only [withDensity_smul_measure] at H
  rw [← map_density_comp _ continuous_norm.measurable hf,
      ← map_density_comp _ continuous_norm.measurable hf,
      ← restrict_withDensity (radialDirection_measurable hA)] at H
  have he := congrArg (fun μ : Measure ℝ => μ B) H
  simp only [Measure.smul_apply,smul_eq_mul] at he
  rw [Measure.map_apply continuous_norm.measurable hB,
      Measure.map_apply continuous_norm.measurable hB,
      Measure.restrict_apply (continuous_norm.measurable hB),inter_comm] at he
  exact he

theorem radialDensity_independence_on_rect (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (f ∘ norm))]
    (A : Set E) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure E).withDensity (f ∘ norm)) (radialDirection ⁻¹' A ∩ norm ⁻¹' B) =
    ((volume : Measure E).withDensity (f ∘ norm)) (radialDirection ⁻¹' A) *
      ((volume : Measure E).withDensity (f ∘ norm)) (norm ⁻¹' B) := by
  let V := volume (closedBall (0:E) 1)
  let W := volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1)
  let μ := (volume : Measure E).withDensity (f ∘ norm)
  have hV0 : V≠0 := by
    exact ne_of_gt (measure_closedBall_pos _ _ (by norm_num))
  have hVfin : V≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have he := radialDensity_rect_factor f hf A hA univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,mul_one] at he
  change V*μ (radialDirection ⁻¹' A)=W at he
  have hh := radialDensity_rect_factor f hf A hA B hB
  change V*μ (radialDirection ⁻¹' A ∩ norm ⁻¹' B)=W*μ (norm ⁻¹' B) at hh
  rw [←he, mul_assoc] at hh
  exact (ENNReal.mul_left_inj hV0 hVfin).mp hh

theorem radialDensity_indepFun (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (f ∘ norm))] :
    IndepFun (radialDirection : E → E) norm ((volume : Measure E).withDensity (f ∘ norm)) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  exact radialDensity_independence_on_rect f hf A hA B hB

theorem radialDensity_same_direction_law (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (f ∘ norm))]
    [IsProbabilityMeasure ((volume : Measure E).withDensity (g ∘ norm))] :
    ((volume : Measure E).withDensity (f ∘ norm)).map radialDirection =
    ((volume : Measure E).withDensity (g ∘ norm)).map radialDirection := by
  ext A hA
  rw [Measure.map_apply radialDirection_measurable hA,Measure.map_apply radialDirection_measurable hA]
  have hfA := radialDensity_rect_factor f hf A hA univ MeasurableSet.univ
  have hgA := radialDensity_rect_factor g hg A hA univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,mul_one] at hfA hgA
  have hv : (volume : Measure E) (closedBall 0 1) ≠ 0 :=
    (measure_closedBall_pos volume 0 (by norm_num)).ne'
  have hv' : (volume : Measure E) (closedBall 0 1) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact (ENNReal.mul_left_inj hv hv').mp (hfA.trans hgA.symm)

#print axioms radialDensity_indepFun
#print axioms radialDensity_same_direction_law
end KiwiLean.S0006

```

## CrossoverDirection.lean

```lean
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
      (uniformIn (axisRadius ⁻¹' C)) (axisRadius ⁻¹' B) := by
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
    Measure.restrict_apply (hD.inter (axisRadius_measurable hB)),
    Measure.restrict_apply (axisRadius_measurable hB)]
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
  exact (ENNReal.mul_left_inj hV hV').mp hh

#print axioms transverse_direction_factor
#print axioms axialUniform_direction_independent
end KiwiLean.S0006

```

## CrossoverDirectionLaw.lean

```lean
import KiwiLean.S0006.CrossoverDirection
import KiwiLean.S0006.RadialDensity
import KiwiLean.S0006.CrossoverSlices

/-! Identification of the transverse angular law under axial volume sampling
with any genuine radial probability density (in particular the Gaussian),
and independence of the slope. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure Metric Set ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem axialUniform_direction_matches_density (C : Set (ℝ × ℝ)) (hC : MeasurableSet C)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure (uniformIn (axisRadius ⁻¹' C : Set (ℝ × F)))]
    [IsProbabilityMeasure ((volume : Measure F).withDensity (f ∘ norm))] :
    (uniformIn (axisRadius ⁻¹' C : Set (ℝ × F))).map (radialDirection ∘ Prod.snd : ℝ × F → F) =
      ((volume : Measure F).withDensity (f ∘ norm)).map radialDirection := by
  ext A hA
  rw [Measure.map_apply (radialDirection_measurable.comp measurable_snd) hA,
    Measure.map_apply radialDirection_measurable hA]
  have h1 := axialUniform_direction_factor A hA C univ hC MeasurableSet.univ
  have h2 := radialDensity_rect_factor f hf A hA univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,mul_one] at h1 h2
  have hV : (volume : Measure F) (closedBall 0 1) ≠ 0 :=
    (measure_closedBall_pos volume 0 (by norm_num)).ne'
  have hV' : (volume : Measure F) (closedBall 0 1) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact (ENNReal.mul_left_inj hV hV').mp (h1.trans h2.symm)

noncomputable def sampleSlope (p : ℝ × F) : ℝ := p.1/‖p.2‖

theorem axialUniform_direction_independent_slope (C : Set (ℝ × ℝ)) (hC : MeasurableSet C)
    [IsProbabilityMeasure (uniformIn (axisRadius ⁻¹' C : Set (ℝ × F)))] :
    IndepFun (radialDirection ∘ Prod.snd : ℝ × F → F) sampleSlope
      (uniformIn (axisRadius ⁻¹' C)) := by
  have H := (axialUniform_direction_independent C hC (F:=F)).comp
    (measurable_id (α:=F))
    (measurable_fst.div measurable_snd : Measurable (fun p : ℝ × ℝ => p.1/p.2))
  exact H

noncomputable def crossoverBodyShape (α : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2^2≤crossRadiusSq α p.1}

lemma crossoverBodyShape_measurable (α : ℝ) : MeasurableSet (crossoverBodyShape α) := by
  unfold crossoverBodyShape crossRadiusSq
  exact measurableSet_le (by fun_prop) (by fun_prop)

lemma crossoverVolume_prob (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    IsProbabilityMeasure (uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F))) := by
  let T := (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F))
  have hs : (closedBall (0:ℝ) (1/2)).prod (closedBall (0:F) (1/2)) ⊆ T := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    change ‖y‖^2≤crossRadiusSq α z
    have hz' : |z|≤1/2 := by simpa [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hz
    have hy' : ‖y‖≤1/2 := by simpa [mem_closedBall,dist_zero_right] using hy
    have hzs := pow_le_pow_left₀ (abs_nonneg z) hz' 2
    rw [sq_abs] at hzs
    have hys := pow_le_pow_left₀ (norm_nonneg y) hy' 2
    rw [crossRadiusSq_eq α z ha.le]
    have hR := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (crossRoot_ge_one α z ha.le) 2
    nlinarith
  have hpos : 0 < (volume : Measure (ℝ × F)) T := by
    apply lt_of_lt_of_le _ (measure_mono hs)
    change 0<((volume : Measure ℝ).prod (volume : Measure F)) _
    rw [Measure.prod_prod]
    exact mul_pos (measure_closedBall_pos volume 0 (by norm_num)) (measure_closedBall_pos volume 0 (by norm_num))
  have hbound : T ⊆ (closedBall (0:ℝ) (1/(1-α))).prod
      (closedBall (0:F) (Real.sqrt (1/(4*α*(1-α))))) := by
    rintro ⟨z,y⟩ hz
    change ‖y‖^2≤crossRadiusSq α z at hz
    refine ⟨?_,?_⟩
    · have h := (crossover_nonempty_iff α z ha.le ha1).mp ((sq_nonneg _).trans hz)
      simpa [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using h
    · rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      exact hz.trans (crossover_radius_max α z ha ha1)
  have hfin : (volume : Measure (ℝ × F)) T ≠ ∞ :=
    ne_top_of_le_ne_top ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top.ne
      (measure_mono hbound)
  constructor
  change (uniformIn T) univ = 1
  rw [uniformIn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin

theorem crossover_actual_body_direction_independent (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    IndepFun (radialDirection ∘ Prod.snd : ℝ × F → F) sampleSlope
      (uniformIn (axisRadius ⁻¹' crossoverBodyShape α)) := by
  letI := crossoverVolume_prob (F:=F) α ha ha1
  exact axialUniform_direction_independent_slope _ (crossoverBodyShape_measurable α)

#print axioms axialUniform_direction_matches_density
#print axioms axialUniform_direction_independent_slope
end KiwiLean.S0006

```

## CrossoverSpan.lean

```lean
import KiwiLean.S0006.CrossoverDirectionLaw

/-! Literal equality of the span of physical samples and the span of their
slope-direction normalized columns. -/
namespace KiwiLean.S0006
open Set WithLp
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
set_option linter.unusedSectionVars false

noncomputable def slopeDirectionColumn (p : ℝ × F) : WithLp 2 (ℝ × F) :=
  toLp 2 (sampleSlope p,radialDirection p.2)

lemma physical_column_eq_smul (p : ℝ × F) (hp : p.2≠0) :
    toLp 2 p = ‖p.2‖ • slopeDirectionColumn p := by
  have hn := norm_ne_zero_iff.mpr hp
  rw [slopeDirectionColumn,← WithLp.toLp_smul]
  congr 1
  apply Prod.ext
  · change p.1=‖p.2‖*(p.1/‖p.2‖)
    field_simp [hn]
  · change p.2=‖p.2‖ • ((‖p.2‖⁻¹:ℝ) • p.2)
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem physical_samples_span_eq {ι : Type*} (p : ι → ℝ × F)
    (hp : ∀ i, (p i).2≠0) :
    Submodule.span ℝ (range (fun i => toLp 2 (p i))) =
      Submodule.span ℝ (range (fun i => slopeDirectionColumn (p i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    rw [physical_column_eq_smul (p i) (hp i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    have H := congrArg (fun y : WithLp 2 (ℝ × F) => ((‖(p i).2‖⁻¹:ℝ) • y))
      (physical_column_eq_smul (p i) (hp i))
    rw [smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp i)),one_smul] at H
    rw [←H]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

#print axioms physical_samples_span_eq
end KiwiLean.S0006

```

## CrossoverCDF.lean

```lean
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! Exact probability comparison between the Gaussian and normalized
inverse-Gram statistics. This lemma makes no continuity assumption on a
limit law; the threshold sandwich can be used at every continuity point. -/
namespace KiwiLean.S0006
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem sublevel_perturbation_bound (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε) :
    μ {w | X w≤t} ≤ μ {w | Y w≤t+ε} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) / ENNReal.ofReal ε := by
  have hsubset : {w | X w≤t} ⊆ {w | Y w≤t+ε} ∪ {w | ε≤|X w-Y w|} := by
    intro w hw
    by_cases h : Y w≤t+ε
    · exact Or.inl h
    · right
      have hh : ε≤Y w-X w := by dsimp at hw; linarith
      exact hh.trans (by linarith [neg_le_abs (X w-Y w)])
  have hMarkov := meas_ge_le_lintegral_div (μ:=μ)
    (f:=fun w => ENNReal.ofReal |X w-Y w|)
    ((hX.sub hY).abs.ennreal_ofReal.aemeasurable) (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top
  have he : {w | ε≤|X w-Y w|} = {w | ENNReal.ofReal ε≤ENNReal.ofReal |X w-Y w|} := by
    ext w
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
  calc
    _ ≤ μ ({w | Y w≤t+ε} ∪ {w | ε≤|X w-Y w|}) := measure_mono hsubset
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by gcongr; rw [he]; exact hMarkov

/-- Complementary lower cdf inequality, in a form that avoids subtracting
infinite extended-real measures. -/
theorem sublevel_perturbation_reverse (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε) :
    μ {w | Y w≤t-ε} ≤ μ {w | X w≤t} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) / ENNReal.ofReal ε := by
  have H := sublevel_perturbation_bound μ Y X hY hX (t-ε) ε hε
  simpa only [sub_add_cancel,abs_sub_comm] using H

/-- The normalized threshold of the inverse-Gram statistic. -/
theorem normalized_threshold_proportional {n k κ : ℝ} (hn : n≠0) (hk : k≠0) (hκ : κ≠0) :
    (n-k)/(2*κ*k) = (1-k/n)/(2*κ*(k/n)) := by
  field_simp [hn,hk,hκ]

theorem normalized_threshold_small_codim {n k λ : ℝ} (hn : n≠0) (hk : k≠0) (hλ : λ≠0)
    (hd : n-k≠0) :
    (n-k)/(2*(λ*(n-k)/n)*k) = 1/(2*λ*(k/n)) := by
  field_simp [hn,hk,hλ,hd]

theorem normalized_threshold_fixed_codim {n k d λ : ℝ} (hn : n≠0) (hk : k≠0) (hλ : λ≠0) :
    d/(2*(λ/n)*k) = d/(2*λ*(k/n)) := by
  field_simp [hn,hk,hλ]

#print axioms sublevel_perturbation_bound
end KiwiLean.S0006

```

## CrossoverCDFLimit.lean

```lean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-! A real-valued cdf sandwich yields the exact limiting probability at
every continuity point, even when each row of the triangular array lives
on a different probability space. -/
namespace KiwiLean.S0006
open Filter
open scoped Topology

theorem cdf_limit_of_sandwich
    (p e : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ)
    (hF : ContinuousAt F t) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ s, Tendsto (fun n => g n s) atTop (𝓝 (F s)))
    (hlo : ∀ δ>0, ∀ᶠ n in atTop, g n (t-δ) ≤ p n + e n/δ)
    (hhi : ∀ δ>0, ∀ᶠ n in atTop, p n ≤ g n (t+δ) + e n/δ) :
    Tendsto p atTop (𝓝 (F t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hF (ε/3) (by linarith)
  let δ := r/2
  have hd : 0<δ := by dsimp [δ]; linarith
  have hd' : δ<r := by dsimp [δ]; linarith
  have hpF := hclose (show dist (t+δ) t<r by rw [Real.dist_eq]; rw [show t+δ-t=δ by ring,abs_of_pos hd]; exact hd')
  have hmF := hclose (show dist (t-δ) t<r by rw [Real.dist_eq]; rw [show t-δ-t= -δ by ring,abs_neg,abs_of_pos hd]; exact hd')
  have hgp := Metric.tendsto_nhds.mp (hg (t+δ)) (ε/3) (by linarith)
  have hgm := Metric.tendsto_nhds.mp (hg (t-δ)) (ε/3) (by linarith)
  have he' : Tendsto (fun n => e n/δ) atTop (𝓝 0) := by
    simpa using he.div_const δ
  have herror := Metric.tendsto_nhds.mp he' (ε/3) (by linarith)
  filter_upwards [hgp,hgm,herror,hlo δ hd,hhi δ hd] with n hp hm heN hl hu
  rw [Real.dist_eq] at hpF hmF hp hm heN ⊢
  rw [sub_zero] at heN
  have hpF' := abs_lt.mp hpF
  have hmF' := abs_lt.mp hmF
  have hp' := abs_lt.mp hp
  have hm' := abs_lt.mp hm
  have heN' := abs_lt.mp heN
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms cdf_limit_of_sandwich
end KiwiLean.S0006

```
