import KiwiLean.R007.ExactCofinalGridThreshold
import KiwiLean.R007.ExactOriginalMovingCutPrice
/-! Place every realized finite cut mesh, not just its zero-boundary
event, on the same Gaussian four-wing sample before changing the
early data, either charge target or the set of probe times. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.CofinalIncoming
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {j:ℕ}[Nonempty (Fin j)]{size:ℕ→ℕ}{a:ℝ}{Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
theorem cofinal_shared_grid_mass (sc:Tendsto size atTop atTop)(p:0<a)(ab:a<SideCLT.b)(x y:CofinalIncoming a size)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq sc p ab).ξ)(hy:z true= -(y.seq sc p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:Fin j→ℝ):
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    (((x.seq sc p ab).gaussianRecord (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)).prod
      ((y.seq sc p ab).gaussianRecord (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2))).real (gridEvent d)=
      μ.real {w|∀i,0≤pinnedTest J (truePin p ab.le) (fun i=>criterion p ab.le (s i) (F i) (F i).continuous) z d w i}:=by
  intro U V
  let K:=fun w=>(isoShapeRecord p ab.le J false z U w,isoShapeRecord p ab.le J true z V w)
  have m:Measurable K:=(isoShape_meas ..).prodMk (isoShape_meas ..)
  have E:μ.map K = ((x.seq sc p ab).gaussianRecord (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)).prod
      ((y.seq sc p ab).gaussianRecord (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2)):=by
    dsimp only [K]
    rw [(two_iso_shapes_indep p ab.le J law z U V).map_prod_eq_prod_map_map (isoShape_meas p ab.le J false z U).aemeasurable (isoShape_meas p ab.le J true z V).aemeasurable]
    exact congrArg₂ Measure.prod ((x.seq sc p ab).concrete_gaussian_record_eq (SideCLT.temperature_large.comp sc) J law false z hx U)
      ((y.seq sc p ab).concrete_gaussian_record_eq (SideCLT.temperature_large.comp sc) J law true z hy V)
  rw [←E,Measure.real_def,Measure.real_def,Measure.map_apply m (gridEvent_meas d)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [oriented_shared_read p ab.le J s F z d] with w hw
  apply propext
  change K w∈gridEvent d ↔ _
  rw [gridEvent_iff]
  apply forall_congr';intro i
  exact iff_of_eq (congrArg (fun u:ℝ=>0≤u) (hw i))
#print axioms cofinal_shared_grid_mass
end KiwiLean.R007.BlockFourier.MacroBridge.CofinalIncoming


