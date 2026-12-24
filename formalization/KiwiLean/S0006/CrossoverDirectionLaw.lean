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
  exact (ENNReal.mul_right_inj hV hV').mp (h1.trans h2.symm)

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
    change 0<((volume : Measure ℝ).prod (volume : Measure F)) ((closedBall (0:ℝ) (1/2)) ×ˢ (closedBall (0:F) (1/2)))
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨measure_closedBall_pos volume 0 (by norm_num),measure_closedBall_pos volume 0 (by norm_num)⟩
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
  let _ := crossoverVolume_prob (F:=F) α ha ha1
  exact axialUniform_direction_independent_slope _ (crossoverBodyShape_measurable α)

#print axioms axialUniform_direction_matches_density
#print axioms axialUniform_direction_independent_slope
end KiwiLean.S0006
