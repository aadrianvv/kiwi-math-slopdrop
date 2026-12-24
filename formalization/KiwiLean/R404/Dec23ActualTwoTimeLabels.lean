import KiwiLean.R398.ArmDomain
import KiwiLean.R404.Dec23GPSCalibration
import KiwiLean.R404.TriangularSiteLawMonotone
/-! Full *joint* equality on the common iid marks. The two Bernoulli
marginals alone cannot identify the critical area at time zero with
the field used to calculate the later signed macroscopic pair events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical

def areaLabels (m:Marks):Site→ℝ:=fun x=>(m x:ℝ)

theorem measurePreserving_areaLabels:MeasurePreserving areaLabels markLaw shortcutUniformProduct:=by
  have sm:Measurable ((↑):Bias→ℝ):=measurable_subtype_coe
  refine ⟨Measurable.of_eval (fun x=>sm.comp (measurable_pi_apply x)),?_⟩
  have one:Measure.map ((↑):Bias→ℝ) volume=shortcutUniformLaw:=
    map_comap_subtype_coe measurableSet_Icc volume
  unfold areaLabels markLaw shortcutUniformProduct
  rw [Measure.infinitePi_map_pi _ (fun _=>sm)]
  simp only [one]

theorem signed_configuration_on_same_labels {r:ℝ}(hr:0<r)(p:Bias)(hp:(p:ℝ)∈Ioo (0:ℝ) 1)(m:Marks):
    process r hr.le m (signedLogTime r p)=shortcutThresholdConfig p (areaLabels m):=by
  rw [←timeOfBias_eq_signedLogTime,process,biasAt_timeOfBias hr p hp]
  funext x
  by_cases h:(m x:ℝ)≤(p:ℝ)
  · exact (show threshold p (m x)=true from decide_eq_true (show m x≤p from h)).trans
      (show shortcutThresholdBit p (m x)=true from ite_eq_left h).symm
  · exact (show threshold p (m x)=false from decide_eq_false (show ¬m x≤p from h)).trans
      (show shortcutThresholdBit p (m x)=false from ite_eq_right h).symm

theorem critical_and_tilted_mark_law {r:ℝ}(hr:0<r)(p:Bias)(hp:(p:ℝ)∈Ioo (0:ℝ) 1):
    markLaw.map (fun m=>(process r hr.le m 0,process r hr.le m (signedLogTime r p)))=
      shortcutUniformProduct.map (fun u=>(shortcutThresholdConfig critical u,shortcutThresholdConfig p u)):=by
  let pair:=fun u=>(shortcutThresholdConfig critical u,shortcutThresholdConfig p u)
  have both:Measurable pair:=(measurePreserving_shortcutThresholdConfig critical).measurable.prodMk
    (measurePreserving_shortcutThresholdConfig p).measurable
  have zero:signedLogTime r critical=0:=by norm_num [signedLogTime,critical]
  have first (m:Marks):process r hr.le m 0=shortcutThresholdConfig critical (areaLabels m):=by
    simpa only [zero] using signed_configuration_on_same_labels hr critical (by norm_num [critical]) m
  calc _ = markLaw.map (pair ∘ areaLabels):=by
            apply congrArg (fun g:Marks→Config×Config=>markLaw.map g)
            funext m
            exact Prod.ext (first m) (signed_configuration_on_same_labels hr p hp m)
       _ = _:=by
            rw [←Measure.map_map both measurePreserving_areaLabels.measurable,measurePreserving_areaLabels.map_eq]

#print axioms measurePreserving_areaLabels
#print axioms critical_and_tilted_mark_law
end KiwiLean.R404.Triangular.GPSMarks
end
