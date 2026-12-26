import KiwiLean.R033.PhysicalErrorMoment
import KiwiLean.R033.PhysicalStreamDefs
/-! The exact square-moment budget for the physical perturbation of a signed
Kac channel, including the reverse-order Brownian primitive.  This holds
on the common all-degrees sample space without requiring the raw
coefficient errors to be independent of the two sign noises. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem errorMark_meas (F:FBM (1/2))(n:ℕ)(R:ℝ):Measurable (physicalErrorMark F n R):=
 (physicalMark_meas F n).add (measurable_const.mul
 (((blockHeight_meas F _).comp (measurable_fst.comp measurable_fst)).add
  ((blockHeight_meas F _).comp (measurable_snd.comp measurable_fst))))

theorem stream_error_moment (F:FBM (1/2))(W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (noise:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    {i:ℕ}{R:ℝ}(rp:0<R)
    (I:Integrable (fun z:DyadicWorld F=>physicalMark F (2^i) (z i)^2) W):
    Integrable (fun z:DyadicWorld F=>physicalErrorMark F (2^i) R (z i)^2) W ∧
    (∫z,physicalErrorMark F (2^i) R (z i)^2 ∂W)≤3*(∫z,physicalMark F (2^i) (z i)^2 ∂W)+
       6*((2*((2^i:ℕ):ℝ))/R)*(∫w,‖F.block 1 w‖^2 ∂F.μ):=by
  let f:=fun z:DyadicWorld F=>z i
  let Q:=W.map f
  have P:MeasurePreserving f W Q:=⟨measurable_pi_apply i,rfl⟩
  have md:Measurable (fun z:SignBlock F (2^i)=>physicalMark F (2^i) z^2):=(physicalMark_meas F (2^i)).pow_const 2
  have me:Measurable (fun z:SignBlock F (2^i)=>physicalErrorMark F (2^i) R z^2):=(errorMark_meas F (2^i) R).pow_const 2
  have ps:MeasurePreserving Prod.fst Q (F.μ.prod F.μ):=by
    refine ⟨measurable_fst,?_⟩
    rw [show Q=W.map f from rfl,Measure.map_map measurable_fst P.measurable]
    exact (noise i).map_eq
  have j:Integrable (fun z:SignBlock F (2^i)=>physicalMark F (2^i) z^2) Q:=
    (P.integrable_comp md.aestronglyMeasurable).mp I
  obtain ⟨ie,bound⟩:=physical_error_moment F (show 0<2^i by positivity) R rp Q ps j
  refine ⟨P.hasLaw.integrable_comp ie,?_⟩
  have a:=P.hasLaw.integral_comp me.aestronglyMeasurable
  have b:=P.hasLaw.integral_comp md.aestronglyMeasurable
  exact a.le.trans (bound.trans_eq (by rw [←b];rfl))
#print axioms stream_error_moment
end KiwiLean.R033
