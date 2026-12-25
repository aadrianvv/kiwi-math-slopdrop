import KiwiLean.R007.ExactOriginalGridPinLimit
import KiwiLean.R007.ExactMovingTwoOriginalFibers
/-! Genuine finite probes at moving unequal partition sides: every
offset may vary with the two true early tolerances, charges and side
means. No independence of the post-pin comparisons is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {j:ℕ}[Nonempty (Fin j)]
theorem grid_with_offsets_cont:Continuous (fun z:(RecordSpace j×RecordSpace j)×(Fin j→ℝ)=>gridMinimum z.2 z.1):=by
  apply Continuous.finset_inf'_apply univ_nonempty
  intro i _
  let proj:RecordSpace j→L[ℝ]ℝ:=PiLp.proj 2 _ i
  exact (((proj.continuous.comp (continuous_fst.comp continuous_fst)).add
    (proj.continuous.comp (continuous_snd.comp continuous_fst))).add ((continuous_apply i).comp continuous_snd))
namespace RankedIncoming
variable {a:ℝ}{Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
theorem true_two_moving_grid (p:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq p ab).ξ)(hy:z true= -(y.seq p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:ℕ→Fin j→ℝ)(e:Fin j→ℝ)(ds:Tendsto d atTop (𝓝 e))
    {α:ℝ}(pos:0<α)(lower:∀i u,u∈Icc a SideCLT.b→α≤F i u):
    let X:=x.seq p ab;let Y:=y.seq p ab
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    let A:=cmVec fun i=>(U i).1;let B:=cmVec fun i=>(U i).2
    let C:=cmVec fun i=>(V i).1;let D:=cmVec fun i=>(V i).2
    let Q:=fun k=>Prod.map (X.physicalRecord A B k) (Y.physicalRecord C D k)
    Tendsto (fun k=>SideCLT.originalScale k^2*((X.law k).prod (Y.law k)).real
      (((lateFiber (w:=x.w k) k (x.low k))×ˢ(lateFiber (w:=y.w k) k (y.low k)))∩(Q k) ⁻¹' gridEvent (d k)))
      atTop (𝓝 (areaDensity (areaCoeff a SideCLT.b) X.ξ*areaDensity (areaCoeff a SideCLT.b) Y.ξ*
        ((X.gaussianRecord A B).prod (Y.gaussianRecord C D)).real (gridEvent e))):=by
  intro X Y U V A B C D Q
  have H:=true_two_grid_no_atom p ab x y J law z hx hy s F e pos lower
  exact moving_two_original_fibers p ab x y A B C D (cmVec_cont _) (cmVec_cont _) (cmVec_cont _) (cmVec_cont _)
    d e ds (fun u=>gridMinimum u.2 u.1) grid_with_offsets_cont H
#print axioms true_two_moving_grid
end RankedIncoming
end KiwiLean.R007.BlockFourier.MacroBridge

