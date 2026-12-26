import KiwiLean.R033.PhysicalNoiseCoordinates
import KiwiLean.R033.ClippedReferenceValue
import KiwiLean.R033.WindowChainInput
/-! A pair of independent *physical* Gaussian test processes realized on the
target coefficient coupling itself, including the partially cut final block.
The next unused noise pair supplies an exact zero-width residual. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem physical_pair_reference {Y:Type}[MeasurableSpace Y]
    (F:FBM.{0} (1/2))(chain:WindowChainInput)(W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(ind:iIndepFun e W)(noise:∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))(H:ℕ):
    ∃Q:PathLaw (windowKernel 2 ((H:ℝ)+2)),∃p:Y→Q.Ω×Q.Ω,MeasurePreserving p W (Q.μ.prod Q.μ) ∧
     ∀(z:Y)(t:ℝ),Q.X t (p z).1=(∑i∈range (prefixCover H),ordinaryRefPulse F i ((H:ℝ)+2) (e i z).1 t) ∧
                Q.X t (p z).2=(∑i∈range (prefixCover H),ordinaryRefPulse F i ((H:ℝ)+2) (e i z).2 t):=by
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  have q:0<(2:ℝ):=by norm_num
  have r:0<R:=by dsimp only [R];positivity
  have first:cutDyad 2 R 0=2:=cutDyad_zero (show 2≤R by dsimp only [R];linarith only [Nat.cast_nonneg (α:=ℝ) H])
  have E:windowKernel 2 ((H:ℝ)+2)=windowKernel (cutDyad 2 R 0) R:=
    congrArg (fun x=>windowKernel x R) first.symm
  rw [E]
  obtain ⟨Q,T,mT,get⟩:=chain N (cutDyad 2 R) (clippedDyadWindow F q r) (zeroResidual F H)
  let a:=fun (z:Y)=>(((fun i:Fin N=>(e i.val z).1),(e N z).1),((fun i:Fin N=>(e i.val z).2),(e N z).2))
  let p:=fun z:Y=>(T (a z).1,T (a z).2)
  have P:MeasurePreserving p W (Q.μ.prod Q.μ):=(mT.prod mT).comp (paired_noise_coordinates W F.μ e ind noise N)
  refine ⟨Q,p,P,?_⟩
  intro z t
  constructor
  · exact (get (a z).1 t).trans (physical_clipped_reference F H (fun i=>(e i z).1) (e N z).1 t)
  · exact (get (a z).2 t).trans (physical_clipped_reference F H (fun i=>(e i z).2) (e N z).2 t)
#print axioms physical_pair_reference
end KiwiLean.R033
