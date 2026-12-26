import KiwiLean.R007.PhysicalCellScale
import KiwiLean.R007.PhysicalAreaRiemann
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Variance clock of the actual centered partition wings. Its
continuum density is positive and decreasing from one. The discrete
physical clock differs from its integral by at most one cell, uniformly
in both the temperature and terminal index. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real Set
open scoped Topology Interval

def continuumSD (x:ℝ):ℝ:=if x=0 then 1 else (x/2)/sinh (x/2)
def varianceDensity (x:ℝ):ℝ:=continuumSD x^2
def clock (x:ℝ):ℝ:=∫u in 0..x,varianceDensity u

theorem physical_sinh_formula {x:ℝ}(p:0<x): cellSD x=continuumSD x :=by
  have P:0<sinh (x/2):=Real.sinh_pos_iff.mpr (by positivity)
  have ex:exp (x/2)*exp (-x/2)=1:=by rw [←Real.exp_add];convert Real.exp_zero using 1;ring
  have ex':exp (-(x/2))*exp (-x/2)=exp (-x):=by rw [←Real.exp_add];congr 1;ring
  have id:(2*sinh (x/2))*exp (-x/2)=1-exp (-x):=by
    calc _=(exp (x/2)-exp (-(x/2)))*exp (-x/2):=by rw [Real.sinh_eq];ring
         _=1-exp (-x):=by rw [sub_mul,ex,ex']
  simp only [cellSD,continuumSD,ite_eq_right p.ne',←id]
  field_simp [(Real.exp_pos (-x/2)).ne',P.ne']

theorem continuum_sd_pos {x:ℝ} (p:0≤x): 0<continuumSD x:=by
  rcases p.eq_or_lt with rfl|px
  · simp [continuumSD]
  · rw [←physical_sinh_formula px];exact cell_sd_positive px

theorem continuum_sd_anti:AntitoneOn continuumSD (Ici 0):=by
  have C:ConvexOn ℝ (Ici 0) sinh:=by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici _) Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh];exact Real.cosh_strictMonoOn.monotoneOn.mono interior_subset
  intro x hx y _ hxy
  change 0≤x at hx
  rcases hx.eq_or_lt with rfl|px
  · by_cases e:y=0
    · simp [e]
    · have py:0<y:=lt_of_le_of_ne hxy (Ne.symm e)
      have p:0<y/2:=by positivity
      simp only [continuumSD,ite_eq_right e,ite_true]
      exact (div_le_one (Real.sinh_pos_iff.mpr p)).mpr (Real.self_le_sinh_iff.mpr p.le)
  · have py:0<y:=px.trans_le hxy
    have X:0<x/2:=by positivity
    have Y:0<y/2:=by positivity
    have H:=C.secant_mono (a:=0) (Set.mem_Ici.mpr (by norm_num)) X.le Y.le
      X.ne' Y.ne' (div_le_div_of_nonneg_right hxy (by norm_num))
    simp only [sub_zero,Real.sinh_zero] at H
    simpa only [continuumSD,ite_eq_right px.ne',ite_eq_right py.ne',inv_div] using
      inv_anti₀ (div_pos (Real.sinh_pos_iff.mpr X) X) H

theorem density_anti:AntitoneOn varianceDensity (Ici 0):=fun _ hx _ hy h=>
  pow_le_pow_left₀ (continuum_sd_pos hy).le (continuum_sd_anti hx hy h) 2

theorem physical_clock_error {M:ℝ}(P:0<M)(d:ℕ):
    let V:=∑i∈range d,cellSD (((i:ℝ)+1)/M)^2
    0≤M*clock ((d:ℝ)/M)-V ∧ M*clock ((d:ℝ)/M)-V≤1:=by
  intro V
  let f:=fun x:ℝ=>varianceDensity (x/M)
  have ant:AntitoneOn f (Icc (0:ℝ) (0+(d:ℝ))):=fun _ hx _ hy h=>
    density_anti (div_nonneg hx.1 P.le) (div_nonneg hy.1 P.le) (div_le_div_of_nonneg_right h P.le)
  have e(i:ℕ): f ((i:ℝ)+1)=cellSD (((i:ℝ)+1)/M)^2:=by
    dsimp only [f,varianceDensity];rw [physical_sinh_formula (div_pos (by positivity) P)]
  have A:V≤M*clock ((d:ℝ)/M):=by
    simpa only [zero_add,Nat.cast_succ,f,intervalIntegral.integral_comp_div varianceDensity P.ne',zero_div,smul_eq_mul,
      ←e,V,clock] using ant.sum_le_integral (a:=d)
  have B:M*clock ((d:ℝ)/M)≤∑i∈range d, f i:=by
    simpa only [zero_add,f,clock,intervalIntegral.integral_comp_div varianceDensity P.ne',zero_div,smul_eq_mul] using ant.integral_le_sum (a:=d)
  have T:=KiwiLean.R007.SideCLT.shifted_telescope (fun j=>f j) d
  have F0:f (0:ℕ)=1:=by simp [f,varianceDensity,continuumSD]
  simp only [F0,Nat.cast_succ,e] at T
  have N:0≤f d:=sq_nonneg _
  change 0≤M*clock ((d:ℝ)/M)-(∑i∈range d,cellSD (((i:ℝ)+1)/M)^2) ∧ _
  constructor <;> linarith only [A,B,T,N]

#print axioms continuum_sd_anti
#print axioms physical_clock_error
end KiwiLean.R007.BlockFourier
