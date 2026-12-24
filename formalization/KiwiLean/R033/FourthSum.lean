import KiwiLean.R033.MaximalPredictable
/-! Genuine fourth-moment recursion for independent (not necessarily
symmetric) real variables, avoiding a black-box moment inequality. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
theorem integrable_power_of_four {X:Ω→ℝ} (mX:Measurable X) (h:MemLp X 4 μ) {j:ℕ} (hj:j≤4):
    Integrable (fun ω=>(X ω)^j) μ:=by
  have hh:MemLp X (j:ℕ) μ:=h.mono_exponent (by exact_mod_cast hj)
  apply (integrable_norm_iff (mX.pow_const j).aestronglyMeasurable).mp
  simpa only [Real.norm_eq_abs,abs_pow] using hh.integrable_norm_pow'

theorem independent_fourth_add {X Y:Ω→ℝ} (h:IndepFun X Y μ) (mx:Measurable X) (my:Measurable Y)
    (hx:MemLp X 4 μ) (hy:MemLp Y 4 μ) (x0:μ[X]=0) (y0:μ[Y]=0):
    (∫ω,(X ω+Y ω)^4 ∂μ)=(∫ω,X ω^4 ∂μ)+6*(∫ω,X ω^2 ∂μ)*(∫ω,Y ω^2 ∂μ)+(∫ω,Y ω^4 ∂μ):=by
  let f:=fun (i j:ℕ) (ω:Ω)=>X ω^i*Y ω^j
  have xy(i j:ℕ):IndepFun (fun ω=>X ω^i) (fun ω=>Y ω^j) μ:=
    h.comp (show Measurable (fun x:ℝ=>x^i) by fun_prop) (show Measurable (fun y:ℝ=>y^j) by fun_prop)
  have fI {i j:ℕ} (ii:i≤4) (jj:j≤4):Integrable (f i j) μ:=(xy i j).integrable_mul
    (integrable_power_of_four mx hx ii) (integrable_power_of_four my hy jj)
  have fE(i j:ℕ): (∫ω,f i j ω ∂μ)=(∫ω,X ω^i ∂μ)*(∫ω,Y ω^j ∂μ):=
    (xy i j).integral_fun_mul_eq_mul_integral (mx.pow_const i).aestronglyMeasurable (my.pow_const j).aestronglyMeasurable
  let A:=fun ω=>X ω^4
  let B:=fun ω=>4*f 3 1 ω
  let C:=fun ω=>6*f 2 2 ω
  let D:=fun ω=>4*f 1 3 ω
  let E:=fun ω=>Y ω^4
  have ai:Integrable A μ:=integrable_power_of_four mx hx (by decide)
  have bi:Integrable B μ:=(fI (i:=3) (j:=1) (by decide) (by decide)).const_mul _
  have ci:Integrable C μ:=(fI (i:=2) (j:=2) (by decide) (by decide)).const_mul _
  have di:Integrable D μ:=(fI (i:=1) (j:=3) (by decide) (by decide)).const_mul _
  have ei:Integrable E μ:=integrable_power_of_four my hy (by decide)
  have expand(ω:Ω):(X ω+Y ω)^4=A ω+B ω+C ω+D ω+E ω:=by dsimp only [A,B,C,D,E,f];ring
  have expr:(fun ω=>(X ω+Y ω)^4)=(((A+B)+C)+D)+E:=funext expand
  rw [expr,integral_add' (((ai.add bi).add ci).add di) ei,integral_add' ((ai.add bi).add ci) di,
    integral_add' (ai.add bi) ci,integral_add' ai bi]
  simp only [A,B,C,D,E,integral_const_mul,fE,pow_one,x0,y0,mul_zero,zero_mul,add_zero]
  ring
#print axioms independent_fourth_add
end KiwiLean.R033
