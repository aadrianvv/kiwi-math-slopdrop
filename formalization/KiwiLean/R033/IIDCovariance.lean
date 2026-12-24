import KiwiLean.R033.HyperbolicGram
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Equality of the actual finite random-polynomial covariance to the truncated
stationary sech kernel. Equal coefficient distributions and centering are
unnecessary for this calculation: independence and unit variances suffice.
Equality of covariances alone is not a persistence result. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def kac (d : ℕ) (u : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range d, C (u i) * X^i

def observe (a : ℕ → Ω → ℝ) (d : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ range d, weight t i * a i ω

theorem kac_eval (d : ℕ) (u : ℕ → ℝ) (x : ℝ) :
    (kac d u).eval x=∑ i∈range d, u i * x^i := by
  simp [kac,Polynomial.eval_finsetSum]

omit [MeasurableSpace Ω] in
theorem observe_kac (a : ℕ → Ω → ℝ) (d : ℕ) (t : ℝ) (ω : Ω) :
    observe a d t ω = amplitude t * (kac d (fun i=>a i ω)).eval (arg t) := by
  rw [kac_eval,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold weight; ring

theorem kac_covariance {a : ℕ → Ω → ℝ}
    (indep : iIndepFun a μ) (L : ∀ i, MemLp (a i) 2 μ)
    (unitVar : ∀ i, Var[a i;μ] = 1) (d : ℕ) (s t : ℝ) :
    cov[observe a d s,observe a d t;μ] = stationary s t * (1-(arg s*arg t)^d) := by
  rw [← finite_gram]
  unfold observe
  rw [covariance_fun_sum_fun_sum' (fun i _ => (L i).const_mul (weight s i))
    (fun j _ => (L j).const_mul (weight t j))]
  simp_rw [covariance_const_mul_left,covariance_const_mul_right]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (L i).aemeasurable,unitVar]; ring
  · intro j _ hj
    rw [(indep.indepFun hj.symm).covariance_eq_zero (L i) (L j)];ring
  · intro h; exact (h hi).elim

theorem kac_covariance_limit {a : ℕ → Ω → ℝ}
    (indep : iIndepFun a μ) (L : ∀ i, MemLp (a i) 2 μ)
    (unitVar : ∀ i, Var[a i;μ] = 1) (s t : ℝ) :
    Filter.Tendsto (fun d : ℕ => cov[observe a d s, observe a d t;μ])
      Filter.atTop (nhds (stationary s t)) := by
  simpa only [kac_covariance indep L unitVar, finite_gram] using finite_gram_limit s t

#print axioms observe_kac
#print axioms kac_covariance
#print axioms kac_covariance_limit
end KiwiLean.R033
