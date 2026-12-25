import KiwiLean.R033.PhysicalSmoothWindow
import KiwiLean.R033.RightRescaling
import KiwiLean.R033.SameCountableGram
/-! All countable original direct and reflected right-end reads have the
same simultaneous physical law as a single normalized [2/R,1] Brownian
endpoint. Thresholds, marks, and monitored frequencies need not agree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory
theorem actual_right_law (F:FBM.{0} (1/2)){Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](H:ℕ)(e:ℕ→Y→F.Ω)
    (ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W F.μ)(J:ℝ)
    {ι:Type}[Countable ι](v:ι→Bool×ℝ)(c:ι→ℝ)
    (ab:2/((H:ℝ)+2)<1):
    let R:ℝ:=(H:ℝ)+2
    W.real {z|∀i,(sqrt R)⁻¹*smoothActualRead F H e (rightLoad (v i).1 (v i).2 R J) z ≤ c i}=
    F.μ.real {z|∀i,unitRightRead F ab.le (J/R) (v i) z≤c i}:=by
  let R:ℝ:=(H:ℝ)+2
  have r0:0<R:=by dsimp only [R];positivity
  let g:=fun i:ι=>rightLoad (v i).1 (v i).2 R J
  let V:=fun (i:ι)(z:Y)=>(sqrt R)⁻¹*smoothActualRead F H e (g i) z
  let U':=fun (i:ι)=>unitRightRead F ab.le (J/R) (v i)
  have gv:IsGaussianProcess V W:=((smooth_actual_gaussian F W H e ind law).comp_right g).smul (fun _=>(sqrt R)⁻¹)
  have gu:IsGaussianProcess U' F.μ:=(smoothBrown_gaussian F ab.le).comp_right (fun i=>rightLoad (v i).1 (v i).2 1 (J/R))
  have mv(i:ι):Measurable (V i):=measurable_const.mul (smooth_world_read_meas F
     (fun i:Fin (prefixCover H)=>e i.val) (fun i=>(law i.val).measurable) _ _ (dyadOld_lt H) (fun _=>g i))
  have mu(i:ι):Measurable (U' i):=smoothBrown_meas F ab.le _
  have cv(i:ι):(∫z,V i z ∂W)=0:=by
    have E:=smooth_world_centered F W (fun i:Fin (prefixCover H)=>e i.val) (fun i=>law i.val) _ _ (dyadOld_lt H) (fun _=>g i)
    simp only [V,integral_const_mul,smoothActualRead,E,mul_zero]
  have cu(i:ι):(∫z,U' i z ∂F.μ)=0:=smoothBrown_centered F ab _
  have matchG(i j:ι):cov[V i,V j;W]=cov[U' i,U' j;F.μ]:=by
    simp only [V,covariance_const_mul_left,covariance_const_mul_right,smooth_actual_gram F W H e ind law]
    rw [←mul_assoc,←mul_inv,←sq,Real.sq_sqrt r0.le]
    exact (two_right_gram_rescale r0 J (v i).2 (v j).2 (v i).1 (v j).1).trans
      (unitRightRead_cov F ab (v i) (v j)).symm
  exact same_countable_gram gv gu mv mu cv cu matchG c
#print axioms actual_right_law
end KiwiLean.R033
