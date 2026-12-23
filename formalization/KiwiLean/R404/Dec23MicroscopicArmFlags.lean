import KiwiLean.R404.TriangularSiteLawMonotone
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularMicroscopicArm

/-! A microscopic area selector in the actual common-uniform coupling, before conditioning on any random macroscopic event. Both signs of the nearcritical perturbation cost exactly the absolute difference of the *ordinary* one-arm probabilities. Measuring only sites belonging to an arbitrarily dependent random selected component can only reduce the price. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology symmDiff BigOperators Classical

abbrev ArmLabels:=Site→ℝ

def siteArmFlag (p:Icc (0:ℝ) 1) (r:ℝ) (z:Site):Set ArmLabels:=
  (shiftConfig z ∘ shortcutThresholdConfig p) ⁻¹' {ω | EuclideanArm r ω}

theorem measurableSet_siteArmFlag (p:Icc (0:ℝ) 1) (r:ℝ) (z:Site):MeasurableSet (siteArmFlag p r z):=
  ((measurableSet_euclideanArm r).preimage (measurePreserving_shiftConfig p z).measurable).preimage
    (measurePreserving_shortcutThresholdConfig p).measurable

theorem siteArmFlag_marginal (p:Icc (0:ℝ) 1) (r:ℝ) (z:Site):
    shortcutUniformProduct.real (siteArmFlag p r z)=euclideanArmProb p r:=
  ((measurePreserving_shiftConfig p z).comp (measurePreserving_shortcutThresholdConfig p)).measureReal_preimage
    (measurableSet_euclideanArm r).nullMeasurableSet

theorem siteArmFlag_mono {p q:Icc (0:ℝ) 1} (h:p≤q) (r:ℝ) (z:Site):siteArmFlag p r z ⊆siteArmFlag q r z:=by
  rintro labels ⟨x,⟨n,path,op⟩,far⟩
  exact ⟨x,⟨n,path,fun i=>shortcutThresholdConfig_increasing h labels (z+path.val i) (op i)⟩,far⟩

def flippedArmFlag (p q:Icc (0:ℝ) 1) (r:ℝ) (z:Site):Set ArmLabels:=siteArmFlag p r z ∆ siteArmFlag q r z

theorem measurableSet_flippedArmFlag (p q:Icc (0:ℝ) 1) (r:ℝ) (z:Site):MeasurableSet (flippedArmFlag p q r z):=
  (measurableSet_siteArmFlag p r z).symmDiff (measurableSet_siteArmFlag q r z)

theorem exact_flag_disagreement (p q:Icc (0:ℝ) 1) (r:ℝ) (z:Site):
    shortcutUniformProduct.real (flippedArmFlag p q r z)=|euclideanArmProb p r-euclideanArmProb q r|:=by
  have E {p q:Icc (0:ℝ) 1} (h:p≤q):shortcutUniformProduct.real (flippedArmFlag p q r z)=euclideanArmProb q r-euclideanArmProb p r:=by
    rw [flippedArmFlag,symmDiff_of_le (siteArmFlag_mono h r z),measureReal_sdiff (siteArmFlag_mono h r z) (measurableSet_siteArmFlag p r z),siteArmFlag_marginal,siteArmFlag_marginal]
  rcases le_total p q with pq|qp
  · have H:=E pq
    have d:0≤euclideanArmProb q r-euclideanArmProb p r:=H ▸ measureReal_nonneg
    simpa only [abs_of_nonpos (by linarith only [d]:euclideanArmProb p r-euclideanArmProb q r≤0),neg_sub] using H
  · have H:=E qp
    have d:0≤euclideanArmProb p r-euclideanArmProb q r:=H ▸ measureReal_nonneg
    rw [abs_of_nonneg d,←H]
    unfold flippedArmFlag
    rw [symmDiff_comm]

def flippedSiteCount (W:Finset Site) (p q:Icc (0:ℝ) 1) (r:ℝ) (v:ArmLabels):ℝ:=
  ∑ z∈W,(flippedArmFlag p q r z).indicator (fun _=>(1:ℝ)) v

theorem exact_flipped_site_expectation (W:Finset Site) (p q:Icc (0:ℝ) 1) (r:ℝ):
    (∫v,flippedSiteCount W p q r v ∂shortcutUniformProduct)=(W.card:ℝ)*|euclideanArmProb p r-euclideanArmProb q r|:=by
  unfold flippedSiteCount
  rw [integral_finsetSum W (fun z _=>(integrable_const 1).indicator (measurableSet_flippedArmFlag p q r z))]
  have E (z:Site): (∫v,(flippedArmFlag p q r z).indicator (fun _=>(1:ℝ)) v ∂shortcutUniformProduct)=|euclideanArmProb p r-euclideanArmProb q r|:=
    (integral_indicator_one (measurableSet_flippedArmFlag p q r z)).trans (exact_flag_disagreement p q r z)
  simp_rw [E]
  simp

/-- The selected sites can depend on all labels and on which whole macroscopic component is being followed, not only on its own independent labels. This pathwise statement does not require the selector to be measurable. -/
def maskedArmCount (W:Finset Site) (keep:ArmLabels→Set Site) (p:Icc (0:ℝ) 1) (r:ℝ) (v:ArmLabels):ℝ:=
  ∑ z∈W,if z∈keep v then (siteArmFlag p r z).indicator (fun _=>(1:ℝ)) v else 0

theorem masked_arm_area_difference (W:Finset Site) (keep:ArmLabels→Set Site) (p q:Icc (0:ℝ) 1) (r:ℝ) (v:ArmLabels):
    |maskedArmCount W keep p r v-maskedArmCount W keep q r v|≤flippedSiteCount W p q r v:=by
  unfold maskedArmCount flippedSiteCount
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _=>?_)
  by_cases k:z∈keep v <;> by_cases P:v∈siteArmFlag p r z <;> by_cases Q:v∈siteArmFlag q r z <;>
    simp [k,P,Q,flippedArmFlag,Set.mem_symmDiff,Set.indicator]

#print axioms exact_flag_disagreement
#print axioms exact_flipped_site_expectation
#print axioms masked_arm_area_difference
end KiwiLean.R404.Triangular.RecordCross
end

