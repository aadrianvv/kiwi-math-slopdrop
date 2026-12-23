import KiwiLean.R404.Dec23SpatialAllRootCrop
import KiwiLean.R404.Dec23ActualGuardMoments
import KiwiLean.R404.Dec23SignedOccupationCost
import KiwiLean.R404.Dec23ShortPairMass
/-! Honest Fubini, stationarity, and all integrability inputs for reading
an actual one-root finite cluster from a bounded pair-data statistic.
Changing the spatially sampled root to zero uses the triangle Bernoulli
product, including supercritical samples with infinite origin volume. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal HeavyRim
open scoped ENNReal symmDiff Classical

theorem physical_label_integral (p:Icc (0:ℝ) 1)(f:Config→ℝ)(m:AEStronglyMeasurable f (siteLaw p)):
    (∫v,f (shortcutThresholdConfig p v) ∂shortcutUniformProduct)=∫w,f w ∂siteLaw p:=by
  let H:=measurePreserving_shortcutThresholdConfig p
  have sm:AEStronglyMeasurable f (Measure.map (shortcutThresholdConfig p) shortcutUniformProduct):=H.map_eq.symm ▸ m
  exact (integral_map H.measurable.aemeasurable sm).symm.trans (congrArg (fun μ:Measure Config=>∫w,f w ∂μ) H.map_eq)

theorem integrable_full_probe (p:Icc (0:ℝ) 1)(f:ℕ→ℝ)(unit:∀a,0≤f a ∧ f a≤1):
    Integrable (fullStatistic f) (siteLaw p):=by
  apply (integrable_const (1:ℝ)).mono' (measurable_fullStatistic f).aestronglyMeasurable
  apply ae_of_all
  intro w
  unfold fullStatistic
  split
  · rw [Real.norm_eq_abs,abs_of_nonneg (unit _).1]
    exact (unit _).2
  · simp

theorem physical_root_sum (p:Icc (0:ℝ) 1)(I:Finset Site)(k:ℝ)(f:ℕ→ℝ)(unit:∀a,0≤f a ∧ f a≤1):
    let X:=fun v=>k*∑z∈I,fullStatistic f (shiftConfig z (shortcutThresholdConfig p v))
    Integrable X shortcutUniformProduct ∧
      (∫v,X v ∂shortcutUniformProduct)=k*(I.card:ℝ)*(∫w,fullStatistic f w ∂siteLaw p):=by
  intro X
  have IF:=integrable_full_probe p f unit
  let S:=fun w=>∑z∈I,fullStatistic f (shiftConfig z w)
  have ys (z:Site):Integrable (fun w=>fullStatistic f (shiftConfig z w)) (siteLaw p):=
    (measurePreserving_shiftConfig p z).integrable_comp_of_integrable IF
  have IS:Integrable S (siteLaw p):=integrable_finsetSum I (fun z _=>ys z)
  have same (z:Site):(∫w,fullStatistic f (shiftConfig z w) ∂siteLaw p)=∫w,fullStatistic f w ∂siteLaw p:=by
    let H:=measurePreserving_shiftConfig p z
    have m:AEStronglyMeasurable (fullStatistic f) (Measure.map (shiftConfig z) (siteLaw p)):=H.map_eq.symm ▸ IF.aestronglyMeasurable
    exact (integral_map H.measurable.aemeasurable m).symm.trans (congrArg (fun μ:Measure Config=>∫w,fullStatistic f w ∂μ) H.map_eq)
  refine ⟨((measurePreserving_shortcutThresholdConfig p).integrable_comp_of_integrable IS).const_mul _,?_⟩
  change (∫v,k*S (shortcutThresholdConfig p v) ∂shortcutUniformProduct)=_
  rw [integral_const_mul,physical_label_integral p S IS.aestronglyMeasurable]
  dsimp only [S]
  rw [integral_finsetSum I (fun z _=>ys z)]
  simp_rw [same]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem integrable_nearRootPairs (p:Icc (0:ℝ) 1)(I W:Finset Site)(M:ℕ):Integrable (nearRootPairs I W M) (siteLaw p):=
  integrable_finsetSum I fun x _=>integrable_finsetSum _ fun y _=>(integrable_const (1:ℝ)).indicator (measurable_sameClusterPair x y)

theorem integrable_occupationError (I:Finset Site)(p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ):Integrable (occupationError I p r s t) shortcutUniformProduct:=
  ((flipCount_integrable I p r).add (flipCount_integrable I p (r/2))).add (crowdCount_integrable I p s t)

theorem integrable_spanRootSq (p:Icc (0:ℝ) 1)(I:Finset Site)(B:Set Site)(k:ℝ):
    Integrable (fun w=>(k*spanRootCount I B w)^2) (siteLaw p):=by
  have m:Measurable (spanRootCount I B):=Finset.measurable_sum I fun z _=>measurable_const.indicator (measurable_hit_terminal z B)
  have nn (w:Config):0≤spanRootCount I B w:=by rw [spanRootCount_eq];positivity
  have bound (w:Config):spanRootCount I B w≤(I.card:ℝ):=by rw [spanRootCount_eq];exact_mod_cast Finset.card_filter_le _ _
  simpa only [mul_pow] using (bounded_spatial_sq_integrable p I _ m nn bound).const_mul (k^2)

theorem crop_count_on_labels (p:Icc (0:ℝ) 1)(I:Finset Site)(m N:ℕ):
    let A:={u|fullStatistic (cropCode m) u≠boxStatistic (cropCode m) N u}
    let X:=fun v=>spatialBandCount I A (shortcutThresholdConfig p v)
    Integrable X shortcutUniformProduct ∧ (∫v,X v ∂shortcutUniformProduct)=(I.card:ℝ)*(siteLaw p).real A:=by
  intro A X
  have me:MeasurableSet A:=measurable_crop_mismatch m N
  have iy:Integrable (spatialBandCount I A) (siteLaw p):=
    integrable_finsetSum I (fun z _=>(integrable_const (1:ℝ)).indicator ((measurePreserving_shiftConfig p z).measurable me))
  exact ⟨(measurePreserving_shortcutThresholdConfig p).integrable_comp_of_integrable iy,
    (physical_label_integral p _ iy.aestronglyMeasurable).trans (spatialBandCount_mean p I me)⟩

#print axioms physical_root_sum
#print axioms crop_count_on_labels
end KiwiLean.R404.Triangular.RecordCross
end
