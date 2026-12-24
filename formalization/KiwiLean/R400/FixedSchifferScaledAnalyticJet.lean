import KiwiLean.R400.FixedSchifferMixedJetProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact real coordinate jets of a holomorphic spatial function

Pull back a complex analytic mismatch by L(x+i y). Its real
x/y/mixed derivatives are L f', iL f', iL² f'' exactly. This
is how the already proved uniform all-orders Cauchy mismatch
estimates enter the mixed real Fourier norm on the unit square.
-/

namespace KiwiLean.R400.FixedSchifferScaledAnalyticJet

open Complex Set Filter
open scoped Topology
open FixedSchifferCompactSolve FixedSchifferMixedJetProduct
noncomputable section

def physical (L : ℝ) : Plane→L[ℝ]ℂ :=
  L • Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem physical_value (L : ℝ) (p : Plane) :
    physical L p=(L:ℂ)*((p.1:ℂ)+(p.2:ℂ)*I) := by
  simp only [physical,smul_apply,ContinuousLinearEquiv.coe_coe,Complex.equivRealProdCLM_symm_apply,
    Complex.real_smul]

theorem physical_re (L : ℝ) (p : Plane) : (physical L p).re=L*p.1 := by
  simp only [physical_value,mul_re,add_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    sub_zero,add_zero]

theorem physical_im (L : ℝ) (p : Plane) : (physical L p).im=L*p.2 := by
  simp only [physical_value,mul_im,add_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    mul_one,add_zero,zero_add]

theorem physical_inverse {L : ℝ} (LNZ : L≠0) (z : ℂ) :
    physical L (z.re/L,z.im/L)=z := by
  apply Complex.ext
  · rw [physical_re]
    field_simp [LNZ]
  · rw [physical_im]
    field_simp [LNZ]

theorem compact_physical_preimage {L : ℝ} (LNZ : L≠0) {K : Set ℂ} (compact : IsCompact K) :
    IsCompact (physical L ⁻¹' K) := by
  let inv : ℂ→Plane := fun z => (z.re/L,z.im/L)
  have cinv : Continuous inv := by fun_prop
  have shape : physical L ⁻¹' K=inv '' K := by
    ext p
    constructor
    · intro h
      refine ⟨physical L p,h,?_⟩
      apply Prod.ext
      · change (physical L p).re/L=p.1
        rw [physical_re]
        field_simp [LNZ]
      · change (physical L p).im/L=p.2
        rw [physical_im]
        field_simp [LNZ]
    · rintro ⟨z,hz,rfl⟩
      change physical L (z.re/L,z.im/L)∈K
      rw [physical_inverse LNZ]
      exact hz
  rw [shape]
  exact compact.image cinv

private theorem physical_direction {f : ℂ→ℂ} {L : ℝ} {p : Plane}
    (af : AnalyticAt ℂ f (physical L p)) (v : Plane) :
    fderiv ℝ (fun u => f (physical L u)) p v=physical L v*deriv f (physical L p) := by
  have d := (af.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
    (physical L).hasFDerivAt
  change HasFDerivAt (fun u => f (physical L u)) _ p at d
  rw [d.fderiv]
  rfl

theorem physical_x_deriv {f : ℂ→ℂ} {L : ℝ} {p : Plane}
    (af : AnalyticAt ℂ f (physical L p)) :
    realPartialX (fun u => f (physical L u)) p=(L:ℂ)*deriv f (physical L p) := by
  change fderiv ℝ (fun u => f (physical L u)) p (1,0)=_
  rw [physical_direction af,physical_value]
  simp

theorem physical_y_deriv {f : ℂ→ℂ} {L : ℝ} {p : Plane}
    (af : AnalyticAt ℂ f (physical L p)) :
    realPartialY (fun u => f (physical L u)) p=(L:ℂ)*I*deriv f (physical L p) := by
  change fderiv ℝ (fun u => f (physical L u)) p (0,1)=_
  rw [physical_direction af,physical_value]
  simp

theorem physical_xy_deriv {f : ℂ→ℂ} {L : ℝ} {p : Plane}
    (af : AnalyticAt ℂ f (physical L p)) :
    realPartialY (realPartialX (fun u => f (physical L u))) p=
      (L:ℂ)^2*I*deriv (deriv f) (physical L p) := by
  have near : realPartialX (fun u => f (physical L u)) =ᶠ[nhds p]
      (fun u => (L:ℂ)*deriv f (physical L u)) := by
    filter_upwards [(physical L).continuous.continuousAt.eventually af.eventually_analyticAt] with q aq
    exact physical_x_deriv aq
  change fderiv ℝ (realPartialX (fun u => f (physical L u))) p (0,1)=_
  have hd := (af.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
    (physical L).hasFDerivAt
  change HasFDerivAt (fun u => deriv f (physical L u)) _ p at hd
  have hM := hd.const_mul (L:ℂ)
  rw [near.fderiv_eq (𝕜:=ℝ),hM.fderiv]
  change (L:ℂ)*(physical L (0,1)*deriv (deriv f) (physical L p))=_
  rw [physical_value]
  push_cast
  ring

theorem physical_mixed_jet_bound {f : ℂ→ℂ} {L A B C : ℝ} {p : Plane}
    (Lp : 0≤L) (af : AnalyticAt ℂ f (physical L p))
    (atValue : ‖f (physical L p)‖≤A) (atFirst : ‖deriv f (physical L p)‖≤B)
    (atSecond : ‖deriv (deriv f) (physical L p)‖≤C) :
    MixedJetBound (fun u => f (physical L u)) p (max A (max (L*B) (L^2*C))) := by
  have nL : ‖(L:ℂ)‖=L := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Lp]
  have bx := mul_le_mul_of_nonneg_left atFirst Lp
  have bxy := mul_le_mul_of_nonneg_left atSecond (sq_nonneg L)
  refine ⟨atValue.trans (le_max_left _ _),?_,?_,?_⟩
  · rw [physical_x_deriv af,norm_mul,nL]
    exact bx.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [physical_y_deriv af,norm_mul,norm_mul,nL,norm_I,mul_one]
    exact bx.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [physical_xy_deriv af,norm_mul,norm_mul,norm_pow,nL,norm_I,mul_one]
    exact bxy.trans ((le_max_right _ _).trans (le_max_right _ _))

end
end KiwiLean.R400.FixedSchifferScaledAnalyticJet
