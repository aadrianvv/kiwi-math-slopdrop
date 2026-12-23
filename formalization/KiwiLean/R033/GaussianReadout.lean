import KiwiLean.R033.IIDCovariance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
/-! Genuine finite-polynomial Gaussian processes, not new random processes
postulated from their covariance: each readout uses the original coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ℕ → Ω → ℝ}

theorem iid_gaussian_process (indep : iIndepFun a μ) (H : ∀ i, HasGaussianLaw (a i) μ) :
    IsGaussianProcess a μ where
  hasGaussianLaw I := by
    have sub := iIndepFun.precomp (g:=fun i:I => (i:ℕ)) Subtype.val_injective indep
    exact iIndepFun.hasGaussianLaw (fun i:I => H i) sub

theorem finite_gaussian_readout (indep : iIndepFun a μ) (H : ∀ i, HasGaussianLaw (a i) μ) (d : ℕ) :
    IsGaussianProcess (observe a d) μ := by
  apply (iid_gaussian_process indep H).of_isGaussianProcess
  intro t
  let I := range d
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i:I, weight t i • ContinuousLinearMap.proj i
  refine ⟨I,L,?_⟩
  intro ω
  simp only [observe,L,_root_.sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Finset.restrict_def]
  exact (I.sum_attach (fun i => weight t i * a i ω)).symm

theorem finite_gaussian_kac [IsProbabilityMeasure μ]
    (indep : iIndepFun a μ) (H : ∀ i, HasGaussianLaw (a i) μ)
    (unitVar : ∀ i, Var[a i;μ]=1) (d : ℕ) :
    IsGaussianProcess (fun t ω=>amplitude t * (kac d (fun i=>a i ω)).eval (arg t)) μ ∧
    ∀s t, cov[observe a d s,observe a d t;μ] = stationary s t * (1-(arg s*arg t)^d) := by
  exact ⟨(finite_gaussian_readout indep H d).congr (fun t=>Filter.Eventually.of_forall (observe_kac a d t)),
    fun s t=>kac_covariance indep (fun i=>(H i).memLp_two) unitVar d s t⟩
#print axioms finite_gaussian_kac
end KiwiLean.R033
