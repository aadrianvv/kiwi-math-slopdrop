import KiwiLean.R007.ExactCofinalOriginalCutPrices
import KiwiLean.R007.ExactSixMarkCofinalTargets
/-! Genuine finite mesh probabilities with the two original sizes:
any cofinal sequence of physical side counts and two realized low
triples converging to their stated finite limits has this explicit
Gaussian regression value. Every count and physical cut is included. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def fixedArrayGaussian {j:ℕ}(a z:ℝ)(F G:ℝ→RecordSpace j):Measure (RecordSpace j):=
  multivariateGaussian ((-z/areaCoeff a SideCLT.b) • crossRecord a SideCLT.b F G) (conditionalMatrix a SideCLT.b F G)
def fixedTwoGridRate {j:ℕ}[Nonempty (Fin j)]{I:Type*}(a:ℝ)(t:I→ℝ)(lab:Fin j→Bool×Option I)
    (u z:ℝ)(A B:ℝ×ℝ×ℝ)(r:ℝ):ℝ:=
  let ξ:=(4*SideCLT.b)*u+(A.2.1+B.2.2);let ψ:=(4*SideCLT.b)*z+(A.2.2+B.2.1)
  let W:=fun i=>probeCM (meshWall t (lab i).2).probe
  let U:=fun i=>orientedPart false (lab i).1 (W i)
  let V:=fun i=>orientedPart true (lab i).1 (W i)
  let L:=fixedArrayGaussian a ξ (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)
  let R:=fixedArrayGaussian a ψ (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2)
  areaDensity (areaCoeff a SideCLT.b) ξ*areaDensity (areaCoeff a SideCLT.b) ψ*
    (L.prod R).real (gridEvent (fun i=>limitGridOffset t A.1 B.1 (A.2.1-A.2.2) (B.2.1-B.2.2) u z (lab i)-r))
namespace SharedIncoming
variable {a:ℝ}{size:ℕ→ℕ}{j:ℕ}[Nonempty (Fin j)]{I:Type*}
theorem true_two_grid_price (p:0<a)(ab:a<SideCLT.b)(S:SharedIncoming a size)
    (sc:Tendsto size atTop atTop)(t:I→ℝ)(ta:∀i,a≤t i)(lab:Fin j→Bool×Option I)
    (surj:Function.Surjective lab)(r:ℝ):
    Tendsto (fun k=>
      let M:=SideCLT.temperature (size k);let q:=SideCLT.originalTilt (size k)
      SideCLT.originalScale (size k)^2*((tailPairLaw q (S.L k) (S.w k)).prod (tailPairLaw q (S.L k) (S.v k))).real
        (((lateFiber (w:=S.w k) (size k) (S.x k))×ˢ(lateFiber (w:=S.v k) (size k) (S.y k)))∩
         {v|twoTrueGrid M q (S.lp k) (S.x k) (S.y k) v.1 v.2 t r}))
        atTop (𝓝 (fixedTwoGridRate a t lab S.u S.z S.A S.B r)):=by
  let W:=fun i:Fin j=>meshWall t (lab i).2
  have wok(i):LateWall.admissible a (W i):=by
    rcases h:(lab i).2 with _|k
    · simp [W,h,meshWall,LateWall.admissible]
    · simpa [W,h,meshWall,LateWall.admissible] using ta k
  let v:=fun k=>trueGridOffset t (SideCLT.temperature (size k)) (SideCLT.originalTilt (size k))
        (S.w k) (S.v k) (S.lp k) (S.x k) (S.y k)
  have V:Tendsto (fun k i=>v k (lab i)-r) atTop (𝓝 (fun i=>S.limitOffset t (lab i)-r)):=by
    rw [tendsto_pi_nhds];intro i
    exact ((tendsto_pi_nhds.mp (S.offset_converges sc t)) (lab i)).sub_const r
  have H:=CofinalIncoming.genuine_cofinal_cut_probabilities sc p ab S.leftRec S.rightRec (fun i=>(lab i).1)
      W wok (fun k i=>v k (lab i)-r) (fun i=>S.limitOffset t (lab i)-r) V
  apply H.congr;intro k
  apply congrArg (fun T:Set (ArrayPair (S.w k)×ArrayPair (S.v k))=>SideCLT.originalScale (size k)^2*
      ((tailPairLaw (SideCLT.originalTilt (size k)) (S.L k) (S.w k)).prod
       (tailPairLaw (SideCLT.originalTilt (size k)) (S.L k) (S.v k))).real
       (((lateFiber (w:=S.w k) (size k) (S.x k))×ˢ(lateFiber (w:=S.v k) (size k) (S.y k)))∩T))
  ext w
  let F:=fun j:Bool×Option I=>0≤selectedRead (SideCLT.temperature (size k)) (SideCLT.originalTilt (size k))
      (S.L k) (S.L k) w.1 w.2 j.1 (meshWall t j.2).probe+
      (trueGridOffset t (SideCLT.temperature (size k)) (SideCLT.originalTilt (size k)) (S.w k) (S.v k) (S.lp k) (S.x k) (S.y k) j-r)
  change (∀i,F (lab i)) ↔ twoTrueGrid (SideCLT.temperature (size k)) (SideCLT.originalTilt (size k))
      (S.lp k) (S.x k) (S.y k) w.1 w.2 t r
  exact (surj.forall (p:=F)).symm.trans (actual_mesh_iff_FDD _ _ (S.lp k) (S.x k) (S.y k) w.1 w.2 t r).symm
#print axioms true_two_grid_price
end SharedIncoming
end KiwiLean.R007.BlockFourier.MacroBridge


