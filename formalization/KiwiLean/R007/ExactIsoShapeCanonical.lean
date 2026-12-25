import KiwiLean.R007.ExactIsoShapeCoordinates
import KiwiLean.R007.ExactIsonormalPinnedRecord
import KiwiLean.R007.ExactTwoAreaRecordLaw
/-! Place the vector weak limits on a **single** four-wing Gaussian
probability space, with two exact original-size pins and no independence
assertion between the two comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]

namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}
theorem concrete_gaussian_record_eq (x:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    (J:FourWing x.a x.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    {i:ℕ}(s:Bool)(z:Bool→ℝ)(hs:z s= -x.ξ)(F:Fin i→WingProfile):
    μ.map (isoShapeRecord x.ap x.ab.le J s z F)=x.gaussianRecord (cmVec fun i=>(F i).1) (cmVec fun i=>(F i).2):=by
  have A:=(x.concrete_isonormal_law large J law s z hs F).tendsto
  have B:=(x.genuine_pinned_vector large (cmVec fun i=>(F i).1) (cmVec fun i=>(F i).2) (cmVec_cont _) (cmVec_cont _)).tendsto
  have eq:=congrArg (fun z:ProbabilityMeasure (RecordSpace i)=>(z:Measure (RecordSpace i))) (tendsto_nhds_unique A B)
  simpa only[ProbabilityMeasure.coe_mk,Measure.map_id,isoShapeRecord,gaussianRecord] using eq
end AreaMarkSequence


#print axioms AreaMarkSequence.concrete_gaussian_record_eq
end KiwiLean.R007.BlockFourier.MacroBridge
