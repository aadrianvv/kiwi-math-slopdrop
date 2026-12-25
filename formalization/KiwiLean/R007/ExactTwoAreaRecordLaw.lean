import KiwiLean.R007.ExactActualPinnedVector
import KiwiLean.R007.ExactPairLateBridgePrice
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Any continuity event of two complete original finite lists of
terminal probes has the genuine joint two-size asymptotic. The
ordinary two shapes are independent but no independence is assumed
between comparisons on their four wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.AreaMarkSequence
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace Matrix Interval
variable {M:ℕ→ℝ}{P:∀k,0<M k}

def gaussianRecord {j:ℕ}(x:AreaMarkSequence M P)(F G:ℝ→RecordSpace j):Measure (RecordSpace j):=
  multivariateGaussian (x.conditionalMean F G) (conditionalMatrix x.a x.b F G)
instance {j:ℕ}(x:AreaMarkSequence M P)(F G:ℝ→RecordSpace j):IsProbabilityMeasure (x.gaussianRecord F G):=by
  unfold gaussianRecord;infer_instance

theorem pair_record_limit {i j:ℕ}(x y:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    (F G:ℝ→RecordSpace i)(H J:ℝ→RecordSpace j)(fc:Continuous F)(gc:Continuous G)(hc:Continuous H)(jc:Continuous J):
    TendstoInDistribution (fun k=>Prod.map (x.physicalRecord F G k) (y.physicalRecord H J k))
      atTop id (fun k=>(x.originalConditional k).prod (y.originalConditional k))
      ((x.gaussianRecord F G).prod (y.gaussianRecord H J)):=by
  have U:=x.genuine_pinned_vector large F G fc gc
  have V:=y.genuine_pinned_vector large H J hc jc
  refine ⟨fun k=>(measurable_of_countable _).aemeasurable,measurable_id.aemeasurable,?_⟩
  have W:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (U.tendsto.prodMk_nhds V.tendsto)
  have Z (k:ℕ):((x.originalConditional k).map (x.physicalRecord F G k)).prod ((y.originalConditional k).map (y.physicalRecord H J k))=
      ((x.originalConditional k).prod (y.originalConditional k)).map (Prod.map (x.physicalRecord F G k) (y.physicalRecord H J k)):=
    Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _)
  have E (k:ℕ):
      ProbabilityMeasure.prod (⟨(x.originalConditional k).map (x.physicalRecord F G k),inferInstance⟩:ProbabilityMeasure (RecordSpace i))
        (⟨(y.originalConditional k).map (y.physicalRecord H J k),inferInstance⟩:ProbabilityMeasure (RecordSpace j))=
        (⟨((x.originalConditional k).prod (y.originalConditional k)).map (Prod.map (x.physicalRecord F G k) (y.physicalRecord H J k)),inferInstance⟩:ProbabilityMeasure _):=Subtype.ext (Z k)
  have W':=W.congr E
  simpa only [ProbabilityMeasure.prod,ProbabilityMeasure.coe_mk,gaussianRecord,Measure.map_id] using W'

theorem joint_pinned_continuity_set {i j:ℕ}(x y:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    (F G:ℝ→RecordSpace i)(H J:ℝ→RecordSpace j)(fc:Continuous F)(gc:Continuous G)(hc:Continuous H)(jc:Continuous J)
    (E:Set (RecordSpace i×RecordSpace j))(em:MeasurableSet E)
    (bd:((x.gaussianRecord F G).prod (y.gaussianRecord H J)) (frontier E)=0):
    let U:=fun k=>Prod.map (x.physicalRecord F G k) (y.physicalRecord H J k)
    Tendsto (fun k=>(M k*sqrt (M k))^2*((x.law k).prod (y.law k)).real ((x.pin k×ˢy.pin k)∩((U k) ⁻¹' E)))
      atTop (𝓝 (areaDensity (areaCoeff x.a x.b) x.ξ * areaDensity (areaCoeff y.a y.b) y.ξ *
        ((x.gaussianRecord F G).prod (y.gaussianRecord H J)).real E)):=by
  intro U
  let V:=(x.gaussianRecord F G).prod (y.gaussianRecord H J)
  let W:=fun k=>(x.originalConditional k).prod (y.originalConditional k)
  have f(k):Measurable (U k):=measurable_of_countable _
  have weak:=(pair_record_limit x y large F G H J fc gc hc jc).tendsto
  have cut:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak
    (show (V.map id) (frontier E)=0 by simpa only[Measure.map_id] using bd)
  have toRT: Tendsto (fun k=>(W k).real ((U k) ⁻¹' E)) atTop (𝓝 (V.real E)):=by
    simp only [Measure.map_id] at cut
    change Tendsto (fun k=>((W k).map (U k)) E) atTop (𝓝 (V E)) at cut
    have Hk(k):(W k).map (U k) E=(W k) ((U k) ⁻¹' E):=Measure.map_apply (f k) em
    apply (ENNReal.tendsto_toReal (measure_ne_top V E)).comp (by simpa only[Hk] using cut)
  apply (((x.modal_unmarked large).mul (y.modal_unmarked large)).mul toRT).congr'
  filter_upwards [x.eventually_feasible large,y.eventually_feasible large] with k hx hy
  have fee:=two_atom_price (x.law k) (y.law k) (x.pin k) (y.pin k) ((U k) ⁻¹' E) (f k em)
  have z:=congrArg ENNReal.toReal fee
  simp only [ENNReal.toReal_mul] at z
  dsimp only[W];rw [originalConditional,ite_eq_right hx,originalConditional,ite_eq_right hy]
  unfold Measure.real
  rw [z];ring

#print axioms joint_pinned_continuity_set
end KiwiLean.R007.BlockFourier.MacroBridge.AreaMarkSequence
