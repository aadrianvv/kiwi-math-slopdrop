import KiwiLean.R033.SechBrownianKernel
import KiwiLean.R033.SechRate
import KiwiLean.P4b.PersistenceRate
import KiwiLean.P4b.LampertiLaw
import KiwiLean.P4b.SlowKernel
/-! Honest grid-to-rate comparison against the same Brownian Lamperti
process at two speeds. No independent grids are substituted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem identified_brownian_kernel (v:ℝ):R (1/2) v=integratedBrownianCov v:=by
  simp only [half_formula,integratedBrownianCov,show -(1/2:ℝ)*v= -(v/2) by ring]
theorem sech_versus_brownian_rate (L:PathLaw stationary) (B:LampertiLaw.{0} (1/2)) {b q:ℝ}
    (hL:HasRate L.samples L.μ b) (hB:HasRate B.samples B.μ q) : q/2 ≤ b ∧ b ≤ q :=by
  constructor
  · have H:=rate_of_grid (q:=(1:ℝ)) (u:=(1/2:ℝ)) (by norm_num) (by norm_num)
       L.meas (ae_of_all _ L.cont) B.measurable B.paths hL hB
    apply (show q/2=1*(1/2:ℝ)*q by ring).trans_le (H ?_)
    intro s _
    let t:↥s→ℝ:=fun i=>i
    let u:=fun i=>(1/2:ℝ)*t i
    have d(i):stationary (t i) (t i)=R (1/2) |u i-u i|:=by rw [sub_self,abs_zero,R_zero (show (0:ℝ)<1/2 by norm_num)];simp [stationary]
    have o(i j):stationary (t i) (t j) ≤ R (1/2) |u i-u j|:=by
      have e : |u i-u j|=|t i-t j|/2:=by
        dsimp only [u];rw [←mul_sub,abs_mul,abs_of_pos (show (0:ℝ)<1/2 by norm_num)];ring
      rw [e,identified_brownian_kernel]
      exact (sech_brownian_sandwich _ _).2
    have G:=slepian_barrier (L.grid t) (centered_grid B.gaussian B.centered B.covariance u) d o 0
    rw [←orthant_law (gaussian_grid L.gaussian t).aemeasurable,←orthant_law (gaussian_grid B.gaussian u).aemeasurable] at G
    simpa only [gridProb,Real.rpow_one,t,u,PathLaw.samples,LampertiLaw.samples] using G
  · have H:=rate_of_grid (q:=(1:ℝ)) (u:=(1:ℝ)) (by norm_num) (by norm_num)
       B.measurable B.paths L.meas (ae_of_all _ L.cont) hB hL
    apply (show b=1*(1:ℝ)*b by ring).trans_le (H ?_)
    intro s _
    let t:↥s→ℝ:=fun i=>i
    have d(i):R (1/2) |t i-t i|=stationary (t i) (t i):=by rw [sub_self,abs_zero,R_zero (show (0:ℝ)<1/2 by norm_num)];simp [stationary]
    have o(i j):R (1/2) |t i-t j| ≤ stationary (t i) (t j):=by
      rw [identified_brownian_kernel]
      exact (sech_brownian_sandwich _ _).1
    have G:=slepian_barrier (centered_grid B.gaussian B.centered B.covariance t) (L.grid t) d o 0
    rw [←orthant_law (gaussian_grid B.gaussian t).aemeasurable,←orthant_law (gaussian_grid L.gaussian t).aemeasurable] at G
    simpa only [gridProb,Real.rpow_one,one_mul,t,PathLaw.samples,LampertiLaw.samples] using G
#print axioms sech_versus_brownian_rate
end KiwiLean.R033
