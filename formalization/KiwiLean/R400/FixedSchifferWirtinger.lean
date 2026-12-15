import KiwiLean.R400.FixedSchifferStraighteningControl
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real differential algebra for Schiffer straightening

A real-linear complex differential is exactly A z+B conjugate(z).
Equality of the Beltrami ratios, in cross-multiplied form, makes
one differential a complex scalar multiple of the other. This is
the exact local algebra used both in Fourier synthesis and when
changing coordinates to obtain a holomorphic competitor.
-/

namespace KiwiLean.R400.FixedSchifferWirtinger

open Complex Filter
open scoped Topology ComplexConjugate
open FixedSchifferStraighteningControl
noncomputable section

def fromWirtinger (a b : ℂ) : ℂ→L[ℝ]ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (conjCLE : ℂ→L[ℝ]ℂ)

theorem fromWirtinger_apply (a b u : ℂ) : fromWirtinger a b u=a*u+b*conj u := rfl

theorem fromWirtinger_norm_le (a b : ℂ) : ‖fromWirtinger a b‖≤‖a‖+‖b‖ := by
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul,conjCLE_norm])

theorem wirtinger_fromWirtinger (a b : ℂ) : wirtinger (fromWirtinger a b)=a := by
  simp only [wirtinger,fromWirtinger_apply,map_one,conj_I,mul_one]
  ring_nf
  rw [I_sq]
  ring

theorem wirtingerBar_fromWirtinger (a b : ℂ) : wirtingerBar (fromWirtinger a b)=b := by
  simp only [wirtingerBar,fromWirtinger_apply,map_one,conj_I,mul_one]
  ring_nf
  rw [I_sq]
  ring

def wirtingerCLM : (ℂ→L[ℝ]ℂ)→L[ℝ]ℂ :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1:ℂ) -
    I • ContinuousLinearMap.apply ℝ ℂ I)

def wirtingerBarCLM : (ℂ→L[ℝ]ℂ)→L[ℝ]ℂ :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1:ℂ) +
    I • ContinuousLinearMap.apply ℝ ℂ I)

@[simp] theorem wirtingerCLM_apply (D : ℂ→L[ℝ]ℂ) : wirtingerCLM D=wirtinger D := by
  simp only [wirtingerCLM,smul_apply,sub_apply,ContinuousLinearMap.apply_apply,smul_eq_mul,wirtinger]
  rw [div_eq_mul_inv,mul_comm]

@[simp] theorem wirtingerBarCLM_apply (D : ℂ→L[ℝ]ℂ) : wirtingerBarCLM D=wirtingerBar D := by
  simp only [wirtingerBarCLM,smul_apply,add_apply,ContinuousLinearMap.apply_apply,smul_eq_mul,
    wirtingerBar]
  rw [div_eq_mul_inv,mul_comm]

theorem fromWirtinger_eq (D : ℂ→L[ℝ]ℂ) :
    fromWirtinger (wirtinger D) (wirtingerBar D)=D := by
  let T := fromWirtinger (wirtinger D) (wirtingerBar D)
  have atOne : T 1=D 1 := by
    simp only [T,fromWirtinger_apply,map_one,mul_one,wirtinger,wirtingerBar]
    ring
  have atI : T I=D I := by
    simp only [T,fromWirtinger_apply,conj_I,wirtinger,wirtingerBar]
    ring_nf
    rw [I_sq]
    ring
  apply ContinuousLinearMap.ext
  intro z
  have coords : z.re • (1:ℂ)+z.im • I=z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  change T z=D z
  calc
    T z = z.re • T 1+z.im • T I := by
      conv_lhs => rw [← coords]
      rw [map_add,map_smul,map_smul]
    _ = z.re • D 1+z.im • D I := by rw [atOne,atI]
    _ = D z := by rw [← map_smul,← map_smul,← map_add,coords]

theorem holomorphic_differential_of_real {f : ℂ→ℂ} {D : ℂ→L[ℝ]ℂ} {z : ℂ}
    (df : HasFDerivAt f D z) (h : wirtingerBar D=0) :
    HasDerivAt f (wirtinger D) z := by
  have exactMap (u : ℂ) : D u=wirtinger D*u := by
    have eq := congrArg (fun T : ℂ→L[ℝ]ℂ => T u) (fromWirtinger_eq D)
    rw [fromWirtinger_apply,h,zero_mul,add_zero] at eq
    exact eq.symm
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have r := hasFDerivAt_iff_isLittleO_nhds_zero.mp df
  simpa only [exactMap,smul_eq_mul,mul_comm] using r

/-- The two real derivatives have the same Beltrami ratio. They differ by a
complex scalar, even when the function on the numerator side is critical. -/
theorem scalar_factor_of_matching_beltrami (X G : ℂ→L[ℝ]ℂ)
    (nonzero : wirtinger X≠0)
    (matching : wirtingerBar G*wirtinger X=wirtinger G*wirtingerBar X) :
    G=(wirtinger G/wirtinger X) • X := by
  have first : (wirtinger G/wirtinger X)*wirtinger X=wirtinger G :=
    div_mul_cancel₀ _ nonzero
  have second : (wirtinger G/wirtinger X)*wirtingerBar X=wirtingerBar G := by
    have h := (eq_div_iff nonzero).2 matching
    rw [h]
    ring
  apply ContinuousLinearMap.ext
  intro u
  have gx := congrArg (fun T : ℂ→L[ℝ]ℂ => T u) (fromWirtinger_eq G)
  have xx := congrArg (fun T : ℂ→L[ℝ]ℂ => T u) (fromWirtinger_eq X)
  change fromWirtinger (wirtinger G) (wirtingerBar G) u=G u at gx
  change fromWirtinger (wirtinger X) (wirtingerBar X) u=X u at xx
  rw [← gx,smul_apply,← xx,fromWirtinger_apply,fromWirtinger_apply,
    smul_eq_mul,mul_add,← mul_assoc,← mul_assoc,first,second]

end
end KiwiLean.R400.FixedSchifferWirtinger
