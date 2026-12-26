import KiwiLean.R033.SmoothBrownianGram
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
/-! Simultaneous genuine Gaussian observations of every weighted physical
Brownian block, summed over ANY finite independent selection. Unlike a
scalar covariance-matched realization, this also retains all joint reads. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory

variable {ι Y:Type*} [Fintype ι] [MeasurableSpace Y]
def smoothWorldRead (F:FBM (1/2))(e:ι→Y→F.Ω)(a b:ι→ℝ)(ab:∀i,a i<b i)(g:ι→SmoothWeight)(z:Y):ℝ:=
  ∑i, smoothBrown F (ab i).le (g i) (e i z)

theorem smooth_world_gaussian (F:FBM (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (e:ι→Y→F.Ω)(ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W F.μ)
    (a b:ι→ℝ)(ab:∀i,a i<b i):IsGaussianProcess (smoothWorldRead F e a b ab) W where
  hasGaussianLaw J:=by
    classical
    let V:=fun i:ι=>F.block (b i-a i) ∘ e i
    have mg(i:ι):Measurable (V i):=(F.block_measurable _).comp (law i).measurable
    have G(i:ι):HasGaussianLaw (V i) W:=by
      constructor
      · exact (mg i).aemeasurable
      · change IsGaussian (W.map (F.block (b i-a i) ∘ e i))
        rw [←Measure.map_map (F.block_measurable _) (law i).measurable,(law i).map_eq]
        exact (F.block_law _).isGaussian_map
    have hind:iIndepFun V W:=ind.comp (fun i=>F.block (b i-a i)) (fun _=>F.block_measurable _)
    let L:(ι→C(I,ℝ))→L[ℝ](J→ℝ):=ContinuousLinearMap.pi fun j=>
      ∑i:ι,(smoothBlock (ab i).le (j.val i)).comp (ContinuousLinearMap.proj i)
    apply ((iIndepFun.hasGaussianLaw G hind).map L).congr
    apply ae_of_all
    intro z;funext j
    simp only [Function.comp_apply,L,ContinuousLinearMap.pi_apply,_root_.sum_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Finset.restrict_def,
      smoothWorldRead,smoothBrown,V]

theorem smooth_world_read_meas (F:FBM (1/2))(e:ι→Y→F.Ω)(m:∀i,Measurable (e i))
    (a b:ι→ℝ)(ab:∀i,a i<b i)(g:ι→SmoothWeight):Measurable (smoothWorldRead F e a b ab g):=
  Finset.measurable_fun_sum _ (fun i _=>(smoothBrown_meas F (ab i).le _).comp (m i))

#print axioms smooth_world_gaussian
end KiwiLean.R033
