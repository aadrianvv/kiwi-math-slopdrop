import KiwiLean.R404.Dec23UnrootedBandMass
import KiwiLean.R404.Dec23GPSBumpExpectation

/-! No strong coupling or integrability estimate on the limiting state is
assumed. The raw scalar law of the unrooted occupation is enough: the true
lattice arm sum supplies uniform integrability at every fixed aperture. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def spatialBandLaw (p:Icc (0:ℝ) 1) (center:Site) (n m t:ℕ):ProbabilityMeasure ℝ:=
  (⟨siteLaw p,inferInstance⟩:ProbabilityMeasure Config).map (normalizedBandOccupation center n m t)

theorem macroscopic_band_of_ordinary_law {p:ℕ→Icc (0:ℝ) 1} (center:Site) (m t:ℕ→ℕ)
    {K b:ℝ} (K0:0≤K) (bp:0<b)
    (bounds:∀ᶠ n:ℕ in atTop,0<m n ∧ 0<t n ∧ 3*t n≤m n ∧ b*(n:ℝ)^(1/volumeExponent)≤(t n:ℝ) ∧
        ∀ x:Site,∀ L:ℕ,0<L→L≤3*t n→(siteLaw (p n)).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    {ν:ProbabilityMeasure ℝ} (weak:Tendsto (fun n=>spatialBandLaw (p n) center n (m n) (t n)) atTop (𝓝 ν)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw (p n)).real (macroscopicSealedBand n (m n) (3*t n))) atTop
      (𝓝 (∫ x:ℝ,max 0 x ∂(ν:Measure ℝ))):=by
  let g:=fun x:ℝ=>max 0 x
  have gc:Continuous g:=continuous_const.max continuous_id
  have nn (x):0≤g x:=le_max_left _ _
  let Y:=fun n=>normalizedBandOccupation center n (m n) (t n)
  let μ:=fun n=>siteLaw (p n)
  let M:=coreSecondConstant K*(400*b^(-armExponent))^2
  have M0:0≤M:=mul_nonneg (coreSecondConstant_pos K).le (sq_nonneg _)
  have underlying (n:ℕ) (mp:0<m n) (cv:3*t n≤m n):
      Measurable (Y n) ∧ (∀ω,g (Y n ω)=Y n ω) ∧ Integrable (fun ω=>(Y n ω)^2) (μ n):=by
    let A:=reservoirCore center (t n)
    let E:=macroscopicSealedBand n (m n) (3*t n)
    let a:ℝ:=(n:ℝ)^(5/91:ℝ)/(A.card:ℝ)
    have a0:0≤a:=div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    have h:Measurable (spatialBandCount A E):=measurable_spatialBandCount A (macroscopic_sealed_band_reads n mp cv).measurableSet
    have hm:Measurable (Y n):=measurable_const.mul h
    have h0 (ω):0≤Y n ω:=mul_nonneg a0 (spatialBandCount_nonneg A E ω)
    have hi (ω):Y n ω≤a*(A.card:ℝ):=mul_le_mul_of_nonneg_left (spatialBandCount_le_card A E ω) a0
    refine ⟨hm,fun ω=>max_eq_right (h0 ω),?_⟩
    apply (integrable_const ((a*(A.card:ℝ))^2)).mono' (hm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (h0 ω) (hi ω) 2
  have moment:∀ᶠ n:ℕ in atTop,GPSBump.Second (spatialBandLaw (p n) center n (m n) (t n):Measure ℝ) g M:=by
    filter_upwards [bounds,eventually_gt_atTop (0:ℕ)] with n ⟨mp,tp,cv,sc,arm⟩ np
    obtain ⟨hm,he,hi⟩:=underlying n mp cv
    change Integrable (fun x=>g x^2) (Measure.map (Y n) (μ n)) ∧ ∫x,g x^2 ∂(Measure.map (Y n) (μ n))≤M
    have gm:=gc.measurable.pow_const 2
    refine ⟨(integrable_map_measure gm.aestronglyMeasurable hm.aemeasurable).mpr (by simpa only [Function.comp_def,he] using hi),?_⟩
    rw [integral_map hm.aemeasurable gm.aestronglyMeasurable]
    simpa only [he] using unrooted_band_second_moment_from_arm (p n) center K0 bp np mp tp cv sc arm
  have H:=GPSBump.expected_of_second weak gc nn M0 moment
  refine H.congr' ?_
  filter_upwards [bounds] with n ⟨mp,_,cv,_,_⟩
  obtain ⟨hm,he,_⟩:=underlying n mp cv
  change (∫x,g x ∂Measure.map (Y n) (μ n))=_
  rw [integral_map hm.aemeasurable gc.measurable.aestronglyMeasurable]
  simpa only [he] using unrooted_band_mean (p n) center n mp cv

#print axioms macroscopic_band_of_ordinary_law
end KiwiLean.R404.Triangular.RecordCross
end
