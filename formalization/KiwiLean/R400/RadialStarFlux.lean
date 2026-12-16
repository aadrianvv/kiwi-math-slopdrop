import KiwiLean.R400.RadialStarDomain
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Flux of the actual positive holomorphic turn

The real part of the normalized star lift has exactly 2π horizontal flux
along every complete safe vertical line. The local Green identity is an
instance of the actual two-dimensional divergence theorem: the second
derivative terms cancel by the Cauchy–Riemann equations. No variational
energy comparison is assumed.
-/

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Interval Topology

namespace KiwiLean.R400.RadialStarFlux

open RadialStarDomain

noncomputable section

/-- Real linear coordinate map, compatible with the actual logarithmic chart. -/
def j : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem j_apply (p : ℝ × ℝ) : j p = point p.1 p.2 :=
  Complex.equivRealProdCLM_symm_apply p

def gx (φ : ℂ → ℂ) (p : ℝ × ℝ) : ℝ := (deriv φ (j p)).re

def gy (φ : ℂ → ℂ) (p : ℝ × ℝ) : ℝ := -(deriv φ (j p)).im

theorem re_hasDerivAt_x {φ : ℂ → ℂ} {x t : ℝ}
    (hφ : AnalyticAt ℂ φ (point x t)) :
    HasDerivAt (fun s : ℝ => (φ (point s t)).re) (gx φ (x,t)) x := by
  have c := (hasDerivAt_id (x:ℂ)).add_const ((t:ℂ)*Complex.I)
  have k := hφ.differentiableAt.hasDerivAt.comp (x:ℂ) c
  have dx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x k.comp_ofReal
  simpa only [Function.comp_def, point, gx, j_apply, id_eq, mul_one, Complex.reCLM_apply] using dx

theorem im_hasDerivAt_t {φ : ℂ → ℂ} {x t : ℝ}
    (hφ : AnalyticAt ℂ φ (point x t)) :
    HasDerivAt (fun s : ℝ => (φ (point x s)).im) (gx φ (x,t)) t := by
  have c := ((hasDerivAt_id (t:ℂ)).mul_const Complex.I).const_add (x:ℂ)
  have k := hφ.differentiableAt.hasDerivAt.comp (t:ℂ) c
  have dt := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t k.comp_ofReal
  simpa only [Function.comp_def, point, gx, j_apply, id_eq, one_mul, Complex.imCLM_apply, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] using dt

private theorem point_turn (x t : ℝ) : point x (t+2*Real.pi) = point x t + turn := by
  simp only [point, turn]
  push_cast
  ring

/-- Cauchy–Riemann converts the top edge's normal derivative integral
to the actual imaginary increment of the marked holomorphic turn. -/
theorem top_edge_flux {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ φ (star L marks))
    (period : ∀ z ∈ star L marks, φ (z+turn) = φ z+turn)
    (x a : ℝ) (left : 0 < x) (right : x < L) :
    (∫ t in a..a+2*Real.pi, gx φ (x,t)) = 2*Real.pi := by
  have safe (t : ℝ) : point x t ∈ star L marks := by
    change (point x t).re < L ∧ (0 < (point x t).re ∨ (point x t).im ∉ forbidden marks)
    simp only [point_re, point_im]
    exact ⟨right, Or.inl left⟩
  have smooth : Continuous (fun t : ℝ => gx φ (x,t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have loc := (analytic _ (safe t)).deriv.continuousAt
    have chart : ContinuousAt (fun s : ℝ => point x s) t := by unfold point; fun_prop
    simpa only [gx, j_apply, Function.comp_def] using
      (Complex.continuous_re.continuousAt.comp (loc.comp chart))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => im_hasDerivAt_t (analytic _ (safe t))) (smooth.intervalIntegrable _ _)]
  rw [point_turn, period _ (safe a), Complex.add_im, turn_im]
  ring

/-- Real Fréchet derivative of the field formed by the first complex derivative. -/
def derivativeField (φ : ℂ → ℂ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv (deriv φ) (j p))).restrictScalars ℝ).comp j

def dgx (φ : ℂ → ℂ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (derivativeField φ p)

def dgy (φ : ℂ → ℂ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  -(Complex.imCLM.comp (derivativeField φ p))

theorem gx_hasFDerivAt {φ : ℂ → ℂ} {p : ℝ × ℝ} (an : AnalyticAt ℂ φ (j p)) :
    HasFDerivAt (gx φ) (dgx φ p) p := by
  have h := (an.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p j.hasFDerivAt
  exact Complex.reCLM.hasFDerivAt.comp p h

theorem gy_hasFDerivAt {φ : ℂ → ℂ} {p : ℝ × ℝ} (an : AnalyticAt ℂ φ (j p)) :
    HasFDerivAt (gy φ) (dgy φ p) p := by
  have h := (an.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p j.hasFDerivAt
  exact (Complex.imCLM.hasFDerivAt.comp p h).neg

/-- The two area terms from the second complex derivative cancel exactly. -/
theorem field_divergence_zero (φ : ℂ → ℂ) (p : ℝ × ℝ) :
    dgx φ p (1,0) + dgy φ p (0,1) = 0 := by
  unfold dgx dgy derivativeField
  simp [j_apply, point, Complex.mul_im, smul_eq_mul]

def paired (φ : ℂ → ℂ) (v : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  gx φ p * (fderiv ℝ v p) (1,0) + gy φ p * (fderiv ℝ v p) (0,1)

private def dxProd (φ : ℂ → ℂ) (v : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  v p • dgx φ p + gx φ p • fderiv ℝ v p

private def dyProd (φ : ℂ → ℂ) (v : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  v p • dgy φ p + gy φ p • fderiv ℝ v p

private theorem div_prod_eq (φ : ℂ → ℂ) (v : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) :
    dxProd φ v p (1,0) + dyProd φ v p (0,1) = paired φ v p := by
  simp only [dxProd, dyProd, paired, add_apply,
    smul_apply, smul_eq_mul]
  linear_combination v p * field_divergence_zero φ p

/-- Green's identity on a single actual logarithmic box. This is the
rectangle-by-rectangle identity used by the trimmed star argument. -/
theorem rectangle_flux_identity_on {φ : ℂ → ℂ} {U : Set ℂ} {V : Set (ℝ × ℝ)}
    (an : AnalyticOnNhd ℂ φ U) (v : (ℝ × ℝ) → ℝ) (vOpen : IsOpen V)
    (smooth : ContDiffOn ℝ 1 v V) (a b c d : ℝ)
    (whole : MapsTo j ([[a,b]] ×ˢ [[c,d]]) U) (insideV : [[a,b]] ×ˢ [[c,d]] ⊆ V) :
    (∫ x in a..b, ∫ y in c..d, paired φ v (x,y)) =
      (((∫ x in a..b, v (x,d) * gy φ (x,d)) -
          ∫ x in a..b, v (x,c) * gy φ (x,c)) +
          ∫ y in c..d, v (b,y) * gx φ (b,y)) -
        ∫ y in c..d, v (a,y) * gx φ (a,y) := by
  let R := [[a,b]] ×ˢ [[c,d]]
  have rect : IsCompact R := isCompact_uIcc.prod isCompact_uIcc
  have cX : ContinuousOn (gx φ) R := fun p hp => (gx_hasFDerivAt (an _ (whole hp))).continuousAt.continuousWithinAt
  have cY : ContinuousOn (gy φ) R := fun p hp => (gy_hasFDerivAt (an _ (whole hp))).continuousAt.continuousWithinAt
  have cv : ContinuousOn v R := smooth.continuousOn.mono insideV
  have cvd : ContinuousOn (fderiv ℝ v) R :=
    (smooth.continuousOn_fderiv_of_isOpen vOpen (by norm_num)).mono insideV
  have cvx : ContinuousOn (fun p => (fderiv ℝ v p) (1,0)) R :=
    cvd.clm_apply continuousOn_const
  have cvy : ContinuousOn (fun p => (fderiv ℝ v p) (0,1)) R :=
    cvd.clm_apply continuousOn_const
  have ci : ContinuousOn (paired φ v) R :=
    (cX.mul cvx).add (cY.mul cvy)
  have ci' : IntegrableOn (fun p => dxProd φ v p (1,0) + dyProd φ v p (0,1)) R := by
    simpa only [div_prod_eq] using ci.integrableOn_compact rect
  have derivV (p : ℝ × ℝ) (hp : p ∈ R) : HasFDerivAt v (fderiv ℝ v p) p :=
    ((smooth.contDiffAt (vOpen.mem_nhds (insideV hp))).differentiableAt (by norm_num)).hasFDerivAt
  have inside : Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d) ⊆ R := by
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have r := integral2_divergence_prod_of_hasFDerivAt (fun p => v p * gx φ p)
    (fun p => v p * gy φ p) (dxProd φ v) (dyProd φ v) a c b d
    (cv.mul cX) (cv.mul cY)
    (fun p hp => by simpa only [dxProd] using
      (derivV p (inside hp)).fun_mul (gx_hasFDerivAt (an _ (whole (inside hp)))))
    (fun p hp => by simpa only [dyProd] using
      (derivV p (inside hp)).fun_mul (gy_hasFDerivAt (an _ (whole (inside hp)))))
    ci'
  simpa only [div_prod_eq] using r

theorem rectangle_flux_identity {φ : ℂ → ℂ} {U : Set ℂ}
    (an : AnalyticOnNhd ℂ φ U) (v : (ℝ × ℝ) → ℝ) (smooth : ContDiff ℝ 1 v)
    (a b c d : ℝ) (whole : MapsTo j ([[a,b]] ×ˢ [[c,d]]) U) :
    (∫ x in a..b, ∫ y in c..d, paired φ v (x,y)) =
      (((∫ x in a..b, v (x,d) * gy φ (x,d)) -
          ∫ x in a..b, v (x,c) * gy φ (x,c)) +
          ∫ y in c..d, v (b,y) * gx φ (b,y)) -
        ∫ y in c..d, v (a,y) * gx φ (a,y) :=
  rectangle_flux_identity_on an v isOpen_univ smooth.contDiffOn a b c d whole (subset_univ _)

/-- The normalized real lift field with values between zero and one. -/
def normalized (φ : ℂ → ℂ) (W : ℝ) (p : ℝ × ℝ) : ℝ :=
  1/2 + W⁻¹ * (φ (j p)).re

def realLiftDeriv (φ : ℂ → ℂ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((((1 : ℂ →L[ℂ] ℂ).smulRight (deriv φ (j p))).restrictScalars ℝ).comp j)

theorem realLiftDeriv_x (φ : ℂ → ℂ) (p : ℝ × ℝ) : realLiftDeriv φ p (1,0) = gx φ p := by
  simp [realLiftDeriv, gx, j_apply, point]

theorem realLiftDeriv_y (φ : ℂ → ℂ) (p : ℝ × ℝ) : realLiftDeriv φ p (0,1) = gy φ p := by
  simp [realLiftDeriv, gy, j_apply, point, smul_eq_mul, Complex.mul_re]

theorem normalized_hasFDerivAt {φ : ℂ → ℂ} {p : ℝ × ℝ} (W : ℝ)
    (h : AnalyticAt ℂ φ (j p)) :
    HasFDerivAt (normalized φ W) (W⁻¹ • realLiftDeriv φ p) p := by
  have a := (h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p j.hasFDerivAt
  have b := Complex.reCLM.hasFDerivAt.comp p a
  have h' := (hasFDerivAt_const (1/2 : ℝ) p).fun_add (b.const_mul W⁻¹)
  rw [zero_add] at h'
  change HasFDerivAt (normalized φ W) (W⁻¹ • realLiftDeriv φ p) p at h'
  exact h'

theorem normalized_mem_Icc {φ : ℂ → ℂ} {W : ℝ} (Wpos : 0 < W) {p : ℝ × ℝ}
    (inner : |(φ (j p)).re| ≤ W/2) : normalized φ W p ∈ Icc (0:ℝ) 1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp inner
  change 0 ≤ 1/2 + W⁻¹ * (φ (j p)).re ∧ 1/2 + W⁻¹ * (φ (j p)).re ≤ 1
  rw [mul_comm, ← div_eq_mul_inv]
  constructor
  · have en := (le_div_iff₀ Wpos).mpr (by linarith : (-1/2 : ℝ)*W ≤ (φ (j p)).re)
    linarith
  · have en := (div_le_iff₀ Wpos).mpr (by linarith : (φ (j p)).re ≤ (1/2:ℝ)*W)
    linarith

theorem deriv_turn {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks))
    (period : ∀ z ∈ star L marks, φ (z+turn) = φ z+turn) {z : ℂ} (hz : z ∈ star L marks) :
    deriv φ (z+turn) = deriv φ z := by
  have h₁ := (an _ (turn_mem hz)).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const turn)
  have h' : HasDerivAt (fun w => φ (w+turn)) (deriv φ (z+turn)) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using h₁
  have h₂ := (an _ hz).differentiableAt.hasDerivAt.add_const turn
  have eq : (fun w => φ (w+turn)) =ᶠ[𝓝 z] fun w => φ w+turn := by
    filter_upwards [(star_open L marks).mem_nhds hz] with w hw
    exact period w hw
  exact h'.unique (h₂.congr_of_eventuallyEq eq)

theorem normalized_top_edge_flux {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ φ (star L marks))
    (period : ∀ z ∈ star L marks, φ (z+turn) = φ z+turn)
    (x a : ℝ) (left : 0 < x) (right : x < L) :
    (∫ t in a..a+2*Real.pi, (Real.pi^2/Real.arcosh 7)⁻¹ * gx φ (x,t)) =
      2*Real.arcosh 7/Real.pi := by
  rw [intervalIntegral.integral_const_mul, top_edge_flux analytic period x a left right]
  have hp := Real.pi_ne_zero
  have hpos : 0 < Real.arcosh 7 := Real.arcosh_pos (by norm_num)
  field_simp

end

end KiwiLean.R400.RadialStarFlux
