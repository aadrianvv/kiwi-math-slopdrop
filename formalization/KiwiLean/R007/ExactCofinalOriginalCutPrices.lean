import KiwiLean.R007.ExactCofinalGridThreshold
import KiwiLean.R007.ExactOriginalMovingCutPrice
/-! True original, cofinally sampled, signed row/reverse-column grid
acceptance with both independent integer sizes fixed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.CofinalIncoming
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {j:ℕ}[Nonempty (Fin j)]{size:ℕ→ℕ}{a:ℝ}
theorem genuine_cofinal_cut_probabilities (sc:Tendsto size atTop atTop)(p:0<a)(ab:a<SideCLT.b)(x y:CofinalIncoming a size)
    (s:Fin j→Bool)(W:Fin j→LateWall)(wok:∀i,(W i).admissible a)
    (d:ℕ→Fin j→ℝ)(e:Fin j→ℝ)(ds:Tendsto d atTop (𝓝 e)):
    let X:=x.seq sc p ab;let Y:=y.seq sc p ab
    let U:=fun i=>orientedPart false (s i) (probeCM (W i).probe);let V:=fun i=>orientedPart true (s i) (probeCM (W i).probe)
    let A:=cmVec fun i=>(U i).1;let B:=cmVec fun i=>(U i).2
    let C:=cmVec fun i=>(V i).1;let D:=cmVec fun i=>(V i).2
    Tendsto (fun k=>SideCLT.originalScale (size k)^2*((X.law k).prod (Y.law k)).real
      (((lateFiber (w:=x.w k) (size k) (x.low k))×ˢ(lateFiber (w:=y.w k) (size k) (y.low k)))∩
       {z|∀i,0≤selectedRead (SideCLT.temperature (size k)) (boltzTilt (SideCLT.temperature (size k)) (SideCLT.temperature_pos (size k)))
          (x.L k) (y.L k) z.1 z.2 (s i) (W i).probe+d k i}))
      atTop (𝓝 (areaDensity (areaCoeff a SideCLT.b) X.ξ*areaDensity (areaCoeff a SideCLT.b) Y.ξ*
        ((X.gaussianRecord A B).prod (Y.gaussianRecord C D)).real (gridEvent e))):=by
  intro X Y U V A B C D
  obtain ⟨Ω,ms,μ,prob,J,law⟩:=KiwiLean.P4a.Isonormal.exists_family (FourWing a SideCLT.b)
  let z:=fun t:Bool=>if t then -Y.ξ else -X.ξ
  have E:=genuine_cofinal_grid sc p ab x y J law z rfl rfl s (fun i=>probeCM (W i).probe) d e ds
    (lt_min zero_lt_one p) (fun i u hu=>(W i).lower (wok i) hu.1)
  apply E.congr;intro k
  congr 2
  apply congrArg (fun T=>((lateFiber (w:=x.w k) (size k) (x.low k))×ˢ(lateFiber (w:=y.w k) (size k) (y.low k)))∩T)
  ext w
  change (X.physicalRecord A B k w.1,Y.physicalRecord C D k w.2)∈gridEvent (d k) ↔ _
  rw [gridEvent_iff]
  apply forall_congr';intro i
  rw [AreaMarkSequence.source_oriented_coordinate X Y (fun l=>(W l).probe) s k w.1 w.2 i]
  rfl
#print axioms genuine_cofinal_cut_probabilities
end KiwiLean.R007.BlockFourier.MacroBridge.CofinalIncoming
