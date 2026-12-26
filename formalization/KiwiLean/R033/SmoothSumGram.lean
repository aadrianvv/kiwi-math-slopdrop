import KiwiLean.R033.SmoothSumGaussian
/-! Genuine finite independent Brownian blocks: any two simultaneous
smooth observations of the whole noise have the exact summed Gram law.
This treats a reference and the opposed end of the literal Kac read
together, rather than only identifying separate process marginals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory
variable {ι Y:Type*} [Fintype ι] [MeasurableSpace Y]
theorem smooth_world_centered (F:FBM (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (e:ι→Y→F.Ω)(law:∀i,MeasurePreserving (e i) W F.μ)
    (a b:ι→ℝ)(ab:∀i,a i<b i)(g:ι→SmoothWeight):
    (∫z,smoothWorldRead F e a b ab g z ∂W)=0:=by
  unfold smoothWorldRead
  have hInt(i:ι):Integrable (fun z=>smoothBrown F (ab i).le (g i) (e i z)) W:=
    (law i).hasLaw.integrable_comp ((smoothBrown_gaussian F (ab i).le).hasGaussianLaw_eval _).integrable
  rw [integral_finsetSum _ (fun i _=>hInt i)]
  apply Finset.sum_eq_zero
  intro i _
  exact ((law i).hasLaw.integral_comp (smoothBrown_meas F (ab i).le _).aestronglyMeasurable).trans (smoothBrown_centered F (ab i) (g i))

theorem smooth_world_gram (F:FBM (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (e:ι→Y→F.Ω)(ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W F.μ)
    (a b:ι→ℝ)(ab:∀i,a i<b i)(g h:ι→SmoothWeight):
    cov[smoothWorldRead F e a b ab g,smoothWorldRead F e a b ab h;W]=
      ∑i,∫y in a i..b i,(h i).w y*(g i).w y:=by
  classical
  let V:=fun (G:ι→SmoothWeight) (i:ι) (z:Y)=>smoothBrown F (ab i).le (G i) (e i z)
  have L(G:ι→SmoothWeight)(i:ι):MemLp (V G i) 2 W:=
    (law i).hasLaw.memLp_comp ((smoothBrown_gaussian F (ab i).le).hasGaussianLaw_eval (G i)).memLp_two
  unfold smoothWorldRead
  rw [covariance_fun_sum_fun_sum' (fun i _=>L g i) (fun j _=>L h j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · have eq:=covariance_map_fun (μ:=W) (smoothBrown_meas F (ab i).le (g i)).aestronglyMeasurable
         (smoothBrown_meas F (ab i).le (h i)).aestronglyMeasurable (law i).measurable.aemeasurable
    rw [(law i).map_eq] at eq
    exact eq.symm.trans (smoothBrown_covariance F (ab i) (g i) (h i))
  · intro j _ hj
    exact ((ind.indepFun hj.symm).comp (smoothBrown_meas F (ab i).le (g i)) (smoothBrown_meas F (ab j).le (h j))).covariance_eq_zero (L g i) (L h j)
  · intro hh;exact (hh hi).elim

#print axioms smooth_world_centered
#print axioms smooth_world_gram
end KiwiLean.R033
