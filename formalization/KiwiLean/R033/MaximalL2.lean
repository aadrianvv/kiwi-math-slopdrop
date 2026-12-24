import KiwiLean.R033.MaximalPredictable
/-! An actual unconditional L² supremum estimate for all partial sums,
in the finite-variance range including heavy-tailed iid coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem independent_maximal_L2 (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (H:∀j,MemLp (a j) 2 μ)
    (center:∀i,μ[a i]=0) (n:ℕ):
    (∫ω, (runAbs (fun j=>a j ω) n)^2 ∂μ)≤4*∑j∈range n,Var[a j;μ]:=by
  let S:=fun ω=>pref (fun j=>a j ω) n
  let B:=fun i ω=>bet (fun j=>a j ω) i
  let V:=fun i ω=>B i ω*a i ω
  have bi (i:ℕ):MemLp (B i) 2 μ:=bet_memLp ma H i
  have vi(i:ℕ):Integrable (V i) μ:=(bi i).integrable_mul (H i)
  have z(i:ℕ):μ[V i]=0:=by
    change (∫ω,B i ω*a i ω ∂μ)=0
    rw [(bet_indep ind ma i).integral_fun_mul_eq_mul_integral (bi i).aestronglyMeasurable (H i).aestronglyMeasurable,center,mul_zero]
  have Si:MemLp S 2 μ:=memLp_finsetSum _ (fun j _=>H j)
  have Smean:μ[S]=0:=by
    dsimp [S,pref]
    rw [integral_finsetSum _ (fun j _=>(H j).integrable (by norm_num))]
    simp only [center,Finset.sum_const_zero]
  have Se:S=∑j∈range n,a j:=by funext ω;simp [S,pref,Finset.sum_apply]
  have Ssecond:(∫ω,S ω^2 ∂μ)=∑j∈range n,Var[a j;μ]:=by
    rw [←variance_of_integral_eq_zero Si.aemeasurable Smean,Se]
    exact IndepFun.variance_sum (fun j _=>H j) (fun _ _ _ _ hij=>ind.indepFun hij)
  have Iv:=integrable_finsetSum (range n) (fun i _=>vi i)
  have Im:= (runAbs_memLp ma H n).integrable_sq
  have bound:=integral_mono Im ((Si.integrable_sq.const_mul 4).sub (Iv.const_mul 4))
    (fun ω=>maximal_path (fun j=>a j ω) n)
  change (∫ω, (runAbs (fun j=>a j ω) n)^2 ∂μ)≤∫ω,4*S ω^2-4*∑i∈range n,V i ω ∂μ at bound
  rw [integral_sub (Si.integrable_sq.const_mul 4) (Iv.const_mul 4),integral_const_mul,integral_const_mul,
    Ssecond,integral_finsetSum _ (fun i _=>vi i)] at bound
  simpa only [z,Finset.sum_const_zero,mul_zero,sub_zero] using bound
#print axioms independent_maximal_L2
end KiwiLean.R033
