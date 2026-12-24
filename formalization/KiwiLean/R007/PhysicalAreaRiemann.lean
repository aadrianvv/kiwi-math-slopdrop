import KiwiLean.R007.PhysicalSideSlope
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
/-! Uniform O(M) centering of the original size, not just a relative
Riemann-sum asymptotic. The integrand at zero is filled by 1. The proof
uses monotonicity of the exponential secant instead of an assumed
Euler--Maclaurin estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

def areaIntegrand (x:ℝ):ℝ:=if x=0 then 1 else x/(exp x-1)

theorem areaIntegrand_nonneg {x:ℝ} (h:0≤x):0≤areaIntegrand x:=by
  rcases h.eq_or_lt with rfl|p
  · simp [areaIntegrand]
  · simp only [areaIntegrand,ite_eq_right p.ne'];exact div_nonneg p.le (sub_nonneg.mpr (one_le_exp_iff.mpr p.le))
theorem areaIntegrand_anti:AntitoneOn areaIntegrand (Ici 0):=by
  intro x hx y _ hxy
  change 0≤x at hx
  rcases hx.eq_or_lt with rfl|px
  · by_cases y0:y=0
    · simp [y0]
    · have py:0<y:=lt_of_le_of_ne hxy (Ne.symm y0)
      simp only [areaIntegrand,ite_eq_right y0,if_true]
      apply (div_le_one (sub_pos.mpr (one_lt_exp_iff.mpr py))).mpr
      linarith only [add_one_le_exp y]
  · have py:0<y:=px.trans_le hxy
    have H:=convexOn_exp.secant_mono (a:=0) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      px.ne' py.ne' hxy
    simp only [sub_zero,exp_zero] at H
    have B:0<(exp x-1)/x:=div_pos (sub_pos.mpr (one_lt_exp_iff.mpr px)) px
    simpa only [areaIntegrand,ite_eq_right px.ne',ite_eq_right py.ne',inv_div] using inv_anti₀ B H

def continuumArea (x:ℝ):ℝ:=x^2+2*(∫z in 0..x,areaIntegrand z)

theorem shifted_telescope (F:ℕ→ℝ) (d:ℕ):
    (∑j∈range d,F j)+F d=F 0+∑j∈range d,F (j+1):=by
  induction d with
  | zero=>simp
  | succ d ih=>rw [sum_range_succ,sum_range_succ];linarith only [ih]

/-- The area normalizer holds with error at most two lattice scales,
uniformly for every side d and scale M>0. -/
theorem true_area_centering {M:ℝ} (hp:0<M) (d:ℕ):
    0≤M^2*continuumArea ((d:ℝ)/M)-targetArea M d ∧
      M^2*continuumArea ((d:ℝ)/M)-targetArea M d≤2*M:=by
  let f:=fun x:ℝ=>areaIntegrand (x/M)
  have ant:AntitoneOn f (Icc (0:ℝ) (0+(d:ℝ))):=fun _ hx _ hy h=>
    areaIntegrand_anti (div_nonneg hx.1 hp.le) (div_nonneg hy.1 hp.le) (div_le_div_of_nonneg_right h hp.le)
  let S:=∑i∈range d,f (i+1)
  let U:=∑i∈range d,f i
  let I:=∫z in 0..((d:ℝ)/M),areaIntegrand z
  have A: S≤M*I := by
    have Z:=ant.sum_le_integral (a:=d)
    simpa only [zero_add,Nat.cast_succ,f,intervalIntegral.integral_comp_div areaIntegrand hp.ne',zero_div,smul_eq_mul] using Z
  have B:M*I≤U:=by
    have Z:=ant.integral_le_sum (a:=d)
    simpa only [zero_add,f,intervalIntegral.integral_comp_div areaIntegrand hp.ne',zero_div,smul_eq_mul] using Z
  have T:U+f d=1+S:=by
    have T0:f (0:ℕ)=1:=by simp [f,areaIntegrand]
    have K:=shifted_telescope (fun j=>f j) d
    rw [T0] at K
    simpa only [U,S,Nat.cast_succ] using K
  have N:0≤f d:=areaIntegrand_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)
  have O: (d:ℝ)^2+2*M*S=targetArea M d:=by
    have K(i:ℕ):M*f ((i:ℝ)+1)=((i:ℝ)+1)/(exp (((i:ℝ)+1)/M)-1):=by
      have P:0<((i:ℝ)+1)/M:=div_pos (by positivity) hp
      simp only [f,areaIntegrand,ite_eq_right P.ne'];field_simp [hp.ne']
    change (d:ℝ)^2+2*M*(∑i∈range d,f ((i:ℝ)+1))=_
    rw [mul_assoc,Finset.mul_sum];simp only [K,targetArea]
  have R:M^2*continuumArea ((d:ℝ)/M)=(d:ℝ)^2+2*M*(M*I):=by
    dsimp only [continuumArea,I];field_simp [hp.ne'] <;> ring
  rw [R,←O]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left A hp.le,mul_le_mul_of_nonneg_left B hp.le,
    congrArg (fun x:ℝ=>M*x) T,mul_nonneg hp.le N]

#print axioms true_area_centering
end KiwiLean.R007.SideCLT
