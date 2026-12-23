import KiwiLean.S0002.PerturbationPolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Normalize

/-! Regularity and symmetries of the actual 18-term radial perturbation on
ordinary Euclidean 3-space (not the coordinate-function sup norm). -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Perturbation NormedSpace
open scoped ContDiff
abbrev E := EuclideanSpace ℝ (Fin 3)
def xyz : E ≃L[ℝ] V ℝ := PiLp.continuousLinearEquiv 2 ℝ _
def fEuclidean (x : E) := perturbation (xyz x)
theorem fEuclidean_smooth (k : WithTop ℕ∞) : ContDiff ℝ k fEuclidean :=
  (smooth_perturbation k).comp xyz.contDiff
theorem fEuclidean_derivative (x n : E) :
    (fderiv ℝ fEuclidean x) n=aIn (1/2) (1/1000) (xyz x) (xyz n) := by
  have P := ((smooth_perturbation 1).differentiable (by simp) (xyz x)).hasFDerivAt.comp x xyz.hasFDerivAt
  exact (congrArg (fun L : E→L[ℝ] ℝ ↦ L n) P.fderiv).trans (actual_normal _ _)


theorem fEuclidean_analytic (x : E) : AnalyticAt ℝ fEuclidean x :=
  (fEuclidean_smooth ⊤).analyticOnNhd x (Set.mem_univ _)

theorem signed_invariant (x : V ℝ) (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i,s i^2=1) :
    perturbation (fun i ↦ s i*x (p i))=perturbation x := by
  have P (i) : s i^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]
  have A : x (p 0)^4+x (p 1)^4+x (p 2)^4=x 0^4+x 1^4+x 2^4 := by
    simpa [Fin.sum_univ_succ,add_assoc] using Equiv.sum_comp p (fun i ↦ x i^4)
  have B : x (p 0)^2*x (p 1)^2*x (p 2)^2=x 0^2*x 1^2*x 2^2 := by
    simpa [Fin.prod_univ_succ,mul_assoc] using Equiv.prod_comp p (fun i ↦ x i^2)
  unfold perturbation fIn rIn tIn
  simp only [mul_pow,P,hs,one_mul]
  rw [A,B]

theorem fEuclidean_even (x : E) : fEuclidean (-x)=fEuclidean x := by
  unfold fEuclidean;rw [map_neg]
  rw [show -(xyz x) = fun i ↦ -(xyz x i) by funext i;rfl]
  simpa using signed_invariant (xyz x) (Equiv.refl _) (fun _ ↦ -1) (fun _ ↦ by norm_num)

/-- The gauge is real analytic off zero, and not only its radial graph. -/
theorem analytic_gauge (ε : ℝ) {x : E} (hx : x≠0) :
    AnalyticAt ℝ (fun y : E ↦ ‖y‖*Real.exp (-ε*fEuclidean (normalize y))) x := by
  apply ContDiffAt.analyticAt
  have N : ContDiffAt ℝ ⊤ (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have d : ContDiffAt ℝ ⊤ (fun y : E ↦ normalize y) x := (N.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact N.mul (contDiffAt_const.mul ((fEuclidean_smooth ⊤).contDiffAt.comp x d)).exp

#print axioms fEuclidean_derivative
#print axioms signed_invariant
#print axioms analytic_gauge
end
end KiwiLean.S0002.PhysicalFourier
