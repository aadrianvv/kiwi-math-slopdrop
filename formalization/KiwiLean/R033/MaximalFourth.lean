import KiwiLean.R033.MaximalFourthPath
import KiwiLean.R033.MaximalPredictable
/-! Genuine L4 Doob estimate for a finite independent centered block.
No probability-threshold or conditional-expectation oracle is an input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem bet4_cube (u:ℕ→ℝ) (i:ℕ):bet4 u i=(bet u i)^3:=by
  simp only [bet4,bet,mul_pow]
  unfold direction;split <;>ring

theorem independent_maximal_L4 (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (H:∀j,MemLp (a j) 4 μ)
    (center:∀i,μ[a i]=0) (n:ℕ):
    (∫ω, (runAbs (fun j=>a j ω) n)^4 ∂μ)≤16*(∫ω,(pref (fun j=>a j ω) n)^4 ∂μ):=by
  let S:=fun ω=>pref (fun j=>a j ω) n
  let B:=fun i ω=>(bet (fun j=>a j ω) i)^3
  let V:=fun i ω=>B i ω*a i ω
  have bi (i:ℕ):Integrable (B i) μ:=by
    have bi0:MemLp (fun ω=>bet (fun j=>a j ω) i) (3:ℕ) μ:=(bet_memLp ma H i).mono_exponent (by norm_num)
    have measB:Measurable (B i):=((bet_meas i).comp (Measurable.of_eval ma)).pow_const 3
    apply (integrable_norm_iff measB.aestronglyMeasurable).mp
    simpa only [B,Real.norm_eq_abs,abs_pow] using bi0.integrable_norm_pow'
  have indB(i:ℕ):IndepFun (B i) (a i) μ:=by
    have e:=(bet_indep ind ma i).comp (show Measurable (fun z:ℝ=>z^3) by fun_prop) (measurable_id (α:=ℝ))
    simpa only [B,Function.comp_def,id_eq] using e
  have vi(i:ℕ):Integrable (V i) μ:=(indB i).integrable_mul (bi i) ((H i).integrable (by norm_num))
  have z(i:ℕ):μ[V i]=0:=by
    change (∫ω,B i ω*a i ω ∂μ)=0
    rw [(indB i).integral_fun_mul_eq_mul_integral (bi i).aestronglyMeasurable (ma i).aestronglyMeasurable,center,mul_zero]
  have Si:MemLp S (4:ℕ) μ:=memLp_finsetSum _ (fun j _=>H j)
  have ev:Even 4:=by decide
  have Sj:Integrable (fun ω=>S ω^4) μ:=by simpa only [Real.norm_eq_abs,ev.pow_abs] using Si.integrable_norm_pow'
  have Ri:MemLp (fun ω=>runAbs (fun j=>a j ω) n) (4:ℕ) μ:=runAbs_memLp ma H n
  have Rj:Integrable (fun ω=>(runAbs (fun j=>a j ω) n)^4) μ:=by simpa only [Real.norm_eq_abs,ev.pow_abs] using Ri.integrable_norm_pow'
  have Iv:=integrable_finsetSum (range n) (fun i _=>vi i)
  have b:=integral_mono Rj ((Sj.const_mul 16).sub (Iv.const_mul 4))
    (fun ω=>by
      change (runAbs (fun j=>a j ω) n)^4≤16*(pref (fun j=>a j ω) n)^4-4*∑i∈range n,(bet (fun j=>a j ω) i)^3*a i ω
      simpa only [bet4_cube] using maximal_four_path (fun j=>a j ω) n)
  change _≤∫ω,16*S ω^4-4*∑i∈range n,V i ω ∂μ at b
  rw [integral_sub (Sj.const_mul 16) (Iv.const_mul 4),integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _=>vi i)] at b
  simpa only [z,Finset.sum_const_zero,mul_zero,sub_zero] using b
#print axioms independent_maximal_L4
end KiwiLean.R033
