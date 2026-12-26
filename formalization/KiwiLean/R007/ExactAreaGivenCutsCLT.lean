import KiwiLean.R007.ExactAreaGivenCuts
import KiwiLean.R007.ExactCurtissGaussian
import Mathlib.Probability.ConditionalProbability

/-! The true discrete size observable, conditioned on all of the original
Durfee cuts and rescaled on its physical M√M scale, converges weakly
to the same centered Gaussian as in the absence of the sign condition. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem all_signs_nonzero (q:Tilt)(d:ℕ):(pairLaw q d) (event d)≠0:=by
  let v:ArrayPair d:=((fun _=>0),(fun _=>0))
  have inevent:v∈event d:=(accepted_iff _).mpr (fun k _=>by simp [rdgap,v])
  have inc:({v}:Set (ArrayPair d))⊆event d:=singleton_subset_iff.mpr inevent
  have P:0<(pairLaw q d).real {v}:=by rw[pairLaw_atom];exact mul_pos (sq_pos_of_pos (sideFactor_pos _ _)) (pow_pos q.property.1 _)
  have B:=P.trans_le (measureReal_mono inc)
  intro h;rw [measureReal_def,h,ENNReal.toReal_zero] at B;exact (lt_irrefl _ B)

def normalizedArea (M:ℝ)(d:ℕ)(v:ArrayPair d):ℝ:=
  ((sizeOfArrays d v:ℝ)-typicalArea d (-1/M))/(M*sqrt M)

def areaGivenCutsLaw {M:ℝ} (p:0<M) (d:ℕ):ProbabilityMeasure ℝ :=
  ⟨(ProbabilityTheory.cond (pairLaw (boltzTilt M p) d) (event d)).map (normalizedArea M d),
   (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      (cond_isProbabilityMeasure (all_signs_nonzero _ _))⟩

theorem mgf_given_cuts_law {M:ℝ}(p:0<M)(d:ℕ)(t:ℝ):
    mgf id (areaGivenCutsLaw p d:Measure ℝ) t =
    (∫v in event d,exp (t*normalizedArea M d v) ∂pairLaw (boltzTilt M p) d) / signPrice p d:=by
  change (∫x,exp (t*id x) ∂(ProbabilityTheory.cond (pairLaw (boltzTilt M p) d) (event d)).map (normalizedArea M d))=_
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simp only [id_eq,signPrice,measureReal_def,div_eq_inv_mul]

theorem conditional_area_clt (M:ℕ→ℝ)(d:ℕ→ℕ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b:ℝ}(bp:0<b)(geom:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)):
    Tendsto (fun n=>areaGivenCutsLaw (p n) (d n)) atTop
      (𝓝 (⟨gaussianReal 0 ⟨2*clock b,mul_nonneg (by norm_num) (clock_positive bp).le⟩,instIsProbabilityMeasureGaussianReal 0 _⟩:ProbabilityMeasure ℝ)):=by
  apply PartitionCurtiss.tendsto_gaussian_of_mgf
  intro t
  simp_rw [mgf_given_cuts_law]
  change Tendsto _ atTop (𝓝 (exp (0*t+(2*clock b)*t^2/2)))
  rw [show 0*t+(2*clock b)*t^2/2=clock b*t^2 by ring]
  exact actual_area_mgf_given_all_cuts M d p large bp geom t

#print axioms conditional_area_clt
end KiwiLean.R007.BlockFourier.Temperature
