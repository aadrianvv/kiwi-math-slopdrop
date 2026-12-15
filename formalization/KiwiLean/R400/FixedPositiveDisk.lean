module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive-real disks: the exact Harnack and first two derivative bounds

For FIXED-COUNTS.md §3, use D = W − L. These are direct Poisson /
Herglotz kernel estimates with boundary mass Re D(0). They do not
assume any Carathéodory coefficient bound. The harmonic-majorant
construction and the estimates (7) remain separate.
-/

namespace KiwiLean.R400.FixedPositiveDisk

open Set Filter Metric MeasureTheory Complex
open scoped Topology
noncomputable section

structure PositiveRealDisk (D : ℂ → ℂ) (r : ℝ) : Prop where
  radius_pos : 0 < r
  analytic : DiffContOnCl ℂ D (ball (0:ℂ) r)
  nonnegative : ∀ z ∈ sphere (0:ℂ) r, 0 ≤ (D z).re

private theorem sphere_continuous {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r) :
    ContinuousOn D (sphere (0:ℂ) r) := by
  apply data.analytic.continuousOn.mono
  rw [closure_ball _ data.radius_pos.ne']
  exact sphere_subset_closedBall

private theorem abs_sphere_of_inside {r : ℝ} (rp : 0 < r) {w : ℂ}
    (wBall : w ∈ ball (0:ℂ) r) : w ∉ sphere (0:ℂ) |r| := by
  rw [abs_of_pos rp]
  intro both
  exact (lt_of_lt_of_eq (mem_ball.mp wBall) (mem_sphere.mp both).symm).false

private theorem real_data_continuous {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r) :
    ContinuousOn (fun z => (D z).re) (sphere (0:ℂ) r) :=
  Complex.continuous_re.comp_continuousOn (sphere_continuous data)

private theorem complex_data_continuous {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r) :
    ContinuousOn (fun z => ((D z).re : ℂ)) (sphere (0:ℂ) r) :=
  Complex.continuous_ofReal.comp_continuousOn (real_data_continuous data)

private theorem re_poisson {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r)
    {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    Real.circleAverage (fun z => (herglotzRieszKernel 0 w z).re * (D z).re) 0 r = (D w).re := by
  have kCont : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 w) (sphere (0:ℂ) |r|) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (abs_sphere_of_inside data.radius_pos inside))
  have integr := ((sphere_continuous data).circleIntegrable data.radius_pos.le).continuousOn_smul kCont
  rw [← data.analytic.circleAverage_re_herglotzRieszKernel_smul inside,
    ← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm integr]
  apply congrArg (fun f : ℂ → ℝ => Real.circleAverage f 0 r)
  funext z
  change (herglotzRieszKernel 0 w z).re * (D z).re =
    (((herglotzRieszKernel 0 w z).re : ℂ) * D z).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem re_boundary_mass {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r) :
    Real.circleAverage (fun z => (D z).re) 0 r = (D 0).re := by
  rw [← re_poisson data (mem_ball_self data.radius_pos)]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have nz : z ≠ 0 := by
    intro eq
    have eqR : (0:ℝ) = r := by simpa [eq, abs_of_pos data.radius_pos] using hz
    exact data.radius_pos.ne' eqR.symm
  simp [herglotzRieszKernel_def, nz]

theorem center_nonnegative {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r) : 0 ≤ (D 0).re := by
  rw [← re_boundary_mass data]
  exact Real.circleAverage_nonneg_of_nonneg (fun z hz => data.nonnegative z
    (by simpa only [abs_of_pos data.radius_pos] using hz))

/-- Lower Harnack bound in the exact form used to bound Re D(0)
from the value at the marked point. -/
theorem harnack_lower {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r)
    {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    ((r-‖w‖)/(r+‖w‖)) * (D 0).re ≤ (D w).re := by
  let k := (r-‖w‖)/(r+‖w‖)
  have kCont : ContinuousOn (fun z => (herglotzRieszKernel 0 w z).re) (sphere (0:ℂ) r) := by
    rw [← abs_of_pos data.radius_pos]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (abs_sphere_of_inside data.radius_pos inside))
  have dCont := real_data_continuous data
  have left : CircleIntegrable (fun z => k * (D z).re) 0 r :=
    (continuousOn_const.mul dCont).circleIntegrable data.radius_pos.le
  have right : CircleIntegrable (fun z => (herglotzRieszKernel 0 w z).re * (D z).re) 0 r :=
    (kCont.mul dCont).circleIntegrable data.radius_pos.le
  have avg := Real.circleAverage_mono left right (fun z hz => by
    have hs : z ∈ sphere (0:ℂ) r := by simpa only [abs_of_pos data.radius_pos] using hz
    have bound : k ≤ (herglotzRieszKernel 0 w z).re := by
      simpa only [sub_zero, herglotzRieszKernel_def] using le_re_herglotzRieszKernel hs inside
    exact mul_le_mul_of_nonneg_right bound (data.nonnegative z hs))
  change Real.circleAverage (fun z => k • (D z).re) 0 r ≤
    Real.circleAverage (fun z => (herglotzRieszKernel 0 w z).re * (D z).re) 0 r at avg
  rwa [Real.circleAverage_fun_smul, re_boundary_mass data, re_poisson data inside] at avg

def holomorphicReadout (r : ℝ) (u : ℂ → ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun z => herglotzRieszKernel 0 w z • (u z : ℂ)) 0 r

def derivativeReadout (r : ℝ) (u : ℂ → ℝ) (k : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun z => ((k:ℂ)*z/(z-w)^n) • (u z : ℂ)) 0 r

private theorem derivative_zero_of_re_eventually_zero {f : ℂ → ℂ} {m x : ℂ}
    (hf : HasDerivAt f m x) (realZero : (fun z => (f z).re) =ᶠ[𝓝 x] (fun _ : ℂ => (0:ℝ))) :
    m = 0 := by
  have d := Complex.reCLM.hasFDerivAt.comp x (hf.hasFDerivAt.restrictScalars ℝ)
  have zero : (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ m).restrictScalars ℝ)) = 0 :=
    d.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq realZero)
  have eval (z : ℂ) : (z*m).re = 0 := by
    have e := congrArg (fun g : ℂ →L[ℝ] ℝ => g z) zero
    change (z*m).re = 0 at e
    exact e
  apply Complex.ext
  · simpa only [one_mul, Complex.zero_re] using eval 1
  · have e := eval I
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at e
    simpa using e

theorem derivative_holomorphic_readout {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r)
    {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    deriv D w = derivativeReadout r (fun z => (D z).re) 2 2 w := by
  let u := fun z => (D z).re
  have ug := (real_data_continuous data).circleIntegrable data.radius_pos.le
  have uc := (complex_data_continuous data).circleIntegrable data.radius_pos.le
  have gDeriv : HasDerivAt (holomorphicReadout r u) (derivativeReadout r u 2 2 w) w :=
    hasDerivAt_circleAverage_herglotzRieszKernel_smul uc (abs_sphere_of_inside data.radius_pos inside)
  have dDeriv := ((data.analytic.differentiableOn w inside).differentiableAt
    (isOpen_ball.mem_nhds inside)).hasDerivAt
  have localZero : (fun z => (D z - holomorphicReadout r u z).re) =ᶠ[𝓝 w] (fun _ : ℂ => (0:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds inside] with v hv
    have po := re_circleAverage_herglotzRieszKernel_smul ug (abs_sphere_of_inside data.radius_pos hv)
    change (D v - holomorphicReadout r u v).re = 0
    rw [Complex.sub_re, holomorphicReadout, po]
    change (D v).re - Real.circleAverage (fun z => (herglotzRieszKernel 0 v z).re * (D z).re) 0 r = 0
    rw [re_poisson data hv, sub_self]
  exact sub_eq_zero.mp (derivative_zero_of_re_eventually_zero (dDeriv.sub gDeriv) localZero)

private theorem derivativeReadout_cauchy {r : ℝ} (rp : 0 < r) (u : ℂ → ℝ)
    (k : ℝ) (n : ℕ) (w : ℂ) :
    derivativeReadout r u k n w =
      (((2 * (Real.pi:ℂ) * I)⁻¹) * (k:ℂ)) •
        ∮ z in C((0:ℂ),r), (z-w)^(-(n:ℤ)) • (u z : ℂ) := by
  rw [derivativeReadout, Real.circleAverage_eq_circleIntegral rp.ne', mul_smul]
  apply congrArg (fun v : ℂ => (2 * (Real.pi:ℂ) * I)⁻¹ • v)
  rw [← circleIntegral.integral_smul]
  apply circleIntegral.integral_congr rp.le
  intro z hz
  have zn : z ≠ 0 := by
    intro e
    have eqR : (0:ℝ) = r := by simpa [e] using hz
    exact rp.ne' eqR.symm
  simp only [sub_zero, zpow_neg, zpow_natCast, smul_eq_mul, div_eq_mul_inv]
  calc
    _ = (z⁻¹*z) * ((k:ℂ) * (((z-w)^n)⁻¹ * (u z:ℂ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ zn, one_mul]

private theorem derivativeReadout_hasDerivAt {D : ℂ → ℂ} {r : ℝ} (data : PositiveRealDisk D r)
    {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    HasDerivAt (derivativeReadout r (fun z => (D z).re) 2 2)
      (derivativeReadout r (fun z => (D z).re) 4 3 w) w := by
  let u := fun z => (D z).re
  have integr := (complex_data_continuous data).circleIntegrable data.radius_pos.le
  have cauchy := hasDerivAt_circleIntegral_sub_zpow_smul (n := (-2:ℤ)) integr
    (abs_sphere_of_inside data.radius_pos inside)
  have equal :
      derivativeReadout r u 2 2 = fun v =>
        (((2*(Real.pi:ℂ)*I)⁻¹) * (2:ℂ)) • ∮ z in C((0:ℂ),r), (z-v)^(-2:ℤ) • (u z:ℂ) := by
    funext v
    exact derivativeReadout_cauchy data.radius_pos u 2 2 v
  rw [equal]
  have d := cauchy.const_smul (((2*(Real.pi:ℂ)*I)⁻¹) * (2:ℂ))
  apply d.congr_deriv
  rw [derivativeReadout_cauchy data.radius_pos]
  norm_num only [Int.cast_neg, Int.cast_ofNat, neg_neg, show (-2:ℤ)-1 = -3 by norm_num,
    smul_smul, Nat.cast_ofNat]
  rw [mul_assoc]
  norm_num

theorem second_derivative_holomorphic_readout {D : ℂ → ℂ} {r : ℝ}
    (data : PositiveRealDisk D r) {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    deriv (deriv D) w = derivativeReadout r (fun z => (D z).re) 4 3 w := by
  have agree : deriv D =ᶠ[𝓝 w] derivativeReadout r (fun z => (D z).re) 2 2 := by
    filter_upwards [isOpen_ball.mem_nhds inside] with z hz
    exact derivative_holomorphic_readout data hz
  exact ((derivativeReadout_hasDerivAt data inside).congr_of_eventuallyEq agree).deriv

private theorem derivativeReadout_norm_bound {D : ℂ → ℂ} {r : ℝ}
    (data : PositiveRealDisk D r) {w : ℂ} (inside : w ∈ ball (0:ℂ) r)
    {k : ℝ} (k0 : 0 ≤ k) (n : ℕ) :
    ‖derivativeReadout r (fun z => (D z).re) k n w‖ ≤
      (k*r/(r-‖w‖)^n) * (D 0).re := by
  let C := k*r/(r-‖w‖)^n
  let u := fun z => (D z).re
  let f := fun z : ℂ => ((k:ℂ)*z/(z-w)^n) • (u z : ℂ)
  have rp := data.radius_pos
  have wr : ‖w‖ < r := by simpa only [mem_ball, dist_zero_right] using inside
  have denom (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : 0 < ‖z-w‖ := by
    have normZ : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hz
    exact (sub_pos.mpr wr).trans_le (by rw [← normZ]; exact norm_sub_norm_le z w)
  have kernelCont : ContinuousOn (fun z : ℂ => ((k:ℂ)*z/(z-w)^n)) (sphere (0:ℂ) r) :=
    (continuousOn_const.mul continuousOn_id).div ((continuousOn_id.sub continuousOn_const).pow _)
      (fun z hz => pow_ne_zero _ (norm_pos_iff.mp (denom z hz)))
  have integrF : CircleIntegrable (fun z => ‖f z‖) 0 r :=
    (kernelCont.smul (complex_data_continuous data)).norm.circleIntegrable rp.le
  have integrC : CircleIntegrable (fun z => C*u z) 0 r :=
    (continuousOn_const.mul (real_data_continuous data)).circleIntegrable rp.le
  have pointwise (z : ℂ) (hz : z ∈ sphere (0:ℂ) |r|) : ‖f z‖ ≤ C*u z := by
    rw [abs_of_pos rp] at hz
    have normZ : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hz
    have near : r-‖w‖ ≤ ‖z-w‖ := by rw [← normZ]; exact norm_sub_norm_le z w
    have nn : 0 ≤ u z := data.nonnegative z hz
    dsimp [f]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg k0, abs_of_nonneg nn, normZ]
    unfold C
    gcongr
  have result := Real.norm_circleAverage_le_circleAverage_norm (f := f) (c := (0:ℂ)) (R := r)
  refine result.trans ((Real.circleAverage_mono integrF integrC pointwise).trans_eq ?_)
  change Real.circleAverage (fun z => C • u z) 0 r = C * (D 0).re
  rw [Real.circleAverage_fun_smul, re_boundary_mass data]
  rfl

/-- Exact first derivative constant in the companion proof. -/
theorem norm_deriv_le {D : ℂ → ℂ} {r : ℝ}
    (data : PositiveRealDisk D r) {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    ‖deriv D w‖ ≤ (2*r/(r-‖w‖)^2) * (D 0).re := by
  rw [derivative_holomorphic_readout data inside]
  exact derivativeReadout_norm_bound data inside (by norm_num) 2

/-- Exact second derivative constant, already divided by 2. -/
theorem norm_second_deriv_half_le {D : ℂ → ℂ} {r : ℝ}
    (data : PositiveRealDisk D r) {w : ℂ} (inside : w ∈ ball (0:ℂ) r) :
    ‖deriv (deriv D) w‖/2 ≤ (2*r/(r-‖w‖)^3) * (D 0).re := by
  rw [second_derivative_holomorphic_readout data inside]
  have integr := derivativeReadout_norm_bound data inside (show (0:ℝ) ≤ 4 by norm_num) 3
  calc
    _ ≤ ((4*r/(r-‖w‖)^3) * (D 0).re)/2 := by gcongr
    _ = _ := by ring

end
end KiwiLean.R400.FixedPositiveDisk
