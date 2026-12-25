import KiwiLean.R007.ExactMovingGridOriginalPrice
import KiwiLean.R007.ExactCofinalMovingFibers
/-! Simultaneous all-positive finite-grid probes for both original
pinned shapes, on any cofinal physical sample-size sequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.CofinalIncoming
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {j:ℕ}[Nonempty (Fin j)]{size:ℕ→ℕ}{a:ℝ}{Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
theorem cofinal_two_grid_no_atom (sc:Tendsto size atTop atTop)(p:0<a)(ab:a<SideCLT.b)(x y:CofinalIncoming a size)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq sc p ab).ξ)(hy:z true= -(y.seq sc p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:Fin j→ℝ){α:ℝ}(pos:0<α)(lower:∀i u,u∈Icc a SideCLT.b→α≤F i u):
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    (((x.seq sc p ab).gaussianRecord (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)).prod
      ((y.seq sc p ab).gaussianRecord (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2))) {v|gridMinimum d v=0}=0:=by
  intro U V
  let K:=fun w=>(isoShapeRecord p ab.le J false z U w,isoShapeRecord p ab.le J true z V w)
  have m:Measurable K:=(isoShape_meas ..).prodMk (isoShape_meas ..)
  have E:μ.map K = ((x.seq sc p ab).gaussianRecord (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)).prod
      ((y.seq sc p ab).gaussianRecord (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2)):=by
    dsimp only [K]
    rw [(two_iso_shapes_indep p ab.le J law z U V).map_prod_eq_prod_map_map (isoShape_meas p ab.le J false z U).aemeasurable (isoShape_meas p ab.le J true z V).aemeasurable]
    exact congrArg₂ Measure.prod ((x.seq sc p ab).concrete_gaussian_record_eq (SideCLT.temperature_large.comp sc) J law false z hx U)
      ((y.seq sc p ab).concrete_gaussian_record_eq (SideCLT.temperature_large.comp sc) J law true z hy V)
  rw [←E]
  change (μ.map K) ((gridMinimum d) ⁻¹' {(0:ℝ)})=0
  rw [Measure.map_apply m ((gridMinimum_cont d).measurable (measurableSet_singleton (0:ℝ)))]
  have N:=actual_pinned_finite_minimum p ab J law s (fun i=>(F i:ℝ→ℝ)) (fun i=>(F i).continuous) pos lower z d 0
  let target:=fun w=>⨅i,pinnedTest J (truePin p ab.le) (fun i=>criterion p ab.le (s i) (F i) (F i).continuous) z d w i
  have ae:∀ᵐ w ∂μ,gridMinimum d (K w)=target w:=by
    filter_upwards [oriented_shared_read p ab.le J s F z d] with w hw
    rw [gridMinimum,min_eq_iInf]
    exact iInf_congr (fun i=>hw i)
  refine le_antisymm ?_ bot_le
  calc _≤μ {w|target w=0}:=by
           apply measure_mono_ae;filter_upwards [ae] with w hw
           intro h;rw [←hw];exact h
       _=0:=N

theorem genuine_cofinal_grid (sc:Tendsto size atTop atTop)(p:0<a)(ab:a<SideCLT.b)(x y:CofinalIncoming a size)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq sc p ab).ξ)(hy:z true= -(y.seq sc p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:ℕ→Fin j→ℝ)(e:Fin j→ℝ)(ds:Tendsto d atTop (𝓝 e))
    {α:ℝ}(pos:0<α)(lower:∀i u,u∈Icc a SideCLT.b→α≤F i u):
    let X:=x.seq sc p ab;let Y:=y.seq sc p ab
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    let A:=cmVec fun i=>(U i).1;let B:=cmVec fun i=>(U i).2
    let C:=cmVec fun i=>(V i).1;let D:=cmVec fun i=>(V i).2
    let Q:=fun k=>Prod.map (X.physicalRecord A B k) (Y.physicalRecord C D k)
    Tendsto (fun k=>SideCLT.originalScale (size k)^2*((X.law k).prod (Y.law k)).real
      (((lateFiber (w:=x.w k) (size k) (x.low k))×ˢ(lateFiber (w:=y.w k) (size k) (y.low k)))∩(Q k) ⁻¹' gridEvent (d k)))
      atTop (𝓝 (areaDensity (areaCoeff a SideCLT.b) X.ξ*areaDensity (areaCoeff a SideCLT.b) Y.ξ*
        ((X.gaussianRecord A B).prod (Y.gaussianRecord C D)).real (gridEvent e))):=by
  intro X Y U V A B C D Q
  have H:=cofinal_two_grid_no_atom sc p ab x y J law z hx hy s F e pos lower
  exact moving_true_residual_fibers sc p ab x y A B C D (cmVec_cont _) (cmVec_cont _) (cmVec_cont _) (cmVec_cont _)
    d e ds (fun u=>gridMinimum u.2 u.1) grid_with_offsets_cont H
#print axioms genuine_cofinal_grid
end KiwiLean.R007.BlockFourier.MacroBridge.CofinalIncoming
