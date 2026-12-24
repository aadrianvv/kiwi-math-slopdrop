import KiwiLean.R033.MaximalPath
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-! Running maxima of genuine independent square-integrable coefficients.
The correction is predictable with respect to the original coefficient
sequence and is independent of the next innovation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} {a:ℕ→Ω→ℝ}
theorem bet_indep (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (i:ℕ):
    IndepFun (fun ω=>bet (fun j=>a j ω) i) (a i) μ:=by
  let I:Set ℕ:=Set.Iio i;let J:Set ℕ:={i}
  have dis:Disjoint I J:=by
    apply Set.disjoint_left.mpr;intro j hj hk
    have e : j = i := hk
    have ji : j < i := hj
    exact (ne_of_lt ji) e
  let F:=fun (v:I→ℝ) (j:ℕ)=>if hj:j < i then v ⟨j,hj⟩ else 0
  have MF:Measurable F:=by
    apply Measurable.of_eval;intro j;by_cases hj:j < i
    · simpa only [F,dite_eq_left hj] using (measurable_pi_apply (⟨j,hj⟩:I))
    · simpa only [F,dite_eq_right hj] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _:(I→ℝ)=>(0:ℝ)))
  have K:=(ind.indepFun_set I J dis ma).comp ((bet_meas i).comp MF) (measurable_pi_apply (⟨i,rfl⟩:J))
  change IndepFun (fun ω=>bet (F (fun k:I=>a k ω)) i) (a i) μ at K
  convert K using 1
  funext ω;exact bet_data (fun j hj=>by simp [F,hj])
theorem runAbs_memLp {p:ℝ≥0∞} (ma:∀j,Measurable (a j)) (h:∀j,MemLp (a j) p μ) (n:ℕ):
    MemLp (fun ω=>runAbs (fun j=>a j ω) n) p μ:=by
  have bare:MemLp (fun ω=>∑j∈range n,|a j ω|) p μ:=memLp_finsetSum _ (fun j _=>by simpa only [Real.norm_eq_abs] using (h j).norm)
  apply bare.mono' (((runAbs_meas n).comp (Measurable.of_eval ma)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω=>by simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (runAbs_nonneg _ _)];exact runAbs_le _ _)
theorem bet_memLp {p:ℝ≥0∞} (ma:∀j,Measurable (a j)) (h:∀j,MemLp (a j) p μ) (n:ℕ):
    MemLp (fun ω=>bet (fun j=>a j ω) n) p μ:=by
  apply (runAbs_memLp ma h n).mono' (((bet_meas n).comp (Measurable.of_eval ma)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall;intro ω
  simp only [Function.comp_apply,Real.norm_eq_abs,bet,abs_mul,abs_of_nonneg (runAbs_nonneg _ _)]
  unfold direction;split <;> simp
#print axioms bet_indep
end KiwiLean.R033
