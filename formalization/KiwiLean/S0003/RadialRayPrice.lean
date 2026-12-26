import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! Genuine radial Dirichlet energy bound. Completing the square pointwise
and using the fundamental theorem of calculus avoids any assumption that
the test function minimizes the capacity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set intervalIntegral
open scoped Interval
theorem radial_resistance (β:ℕ) (bp:0<β) {R T:ℝ} (rp:0<R) (rt:R≤T) :
    (∫ x in R..T,(x^(β+1))⁻¹) = ((R^β)⁻¹-(T^β)⁻¹)/(β:ℝ) := by
  have h0:(0:ℝ)∉uIcc R T:=by rw [uIcc_of_le rt];exact fun h=>rp.not_ge h.1
  have e: -((β+1:ℕ):ℤ)+1=-(β:ℤ):=by omega
  have h:=integral_zpow (a:=R) (b:=T) (n:= -((β+1:ℕ):ℤ)) (.inr ⟨by omega,h0⟩)
  rw [e] at h
  simp only [zpow_neg,zpow_natCast] at h
  rw [h]; push_cast; ring

theorem radial_ray_energy (β:ℕ) (bp:0<β) {R T:ℝ} (rp:0<R) (rt:R≤T)
    (F g:ℝ→ℝ) (der:∀x∈uIcc R T, HasDerivAt F (g x) x)
    (gc:ContinuousOn g (uIcc R T)) (first:1≤F R) (last:F T=0) :
    (β:ℝ)*R^β ≤ ∫ x in R..T,x^(β+1)*(g x)^2 := by
  let a:ℝ:=(β:ℝ)*R^β
  have ap:0<a:=by dsimp [a]; positivity
  have rt0 (x:ℝ) (hx:x∈uIcc R T):0<x:= by
    rw [uIcc_of_le rt] at hx
    exact rp.trans_le hx.1
  have hgi := gc.intervalIntegrable (μ:=volume)
  have hec : ContinuousOn (fun x:ℝ=>x^(β+1)*(g x)^2) (uIcc R T) :=
    (continuousOn_id.pow _).mul (gc.pow _)
  have hres : ContinuousOn (fun x:ℝ=>(x^(β+1))⁻¹) (uIcc R T) :=
    (continuousOn_id.pow _).inv₀ (fun x hx=>(pow_pos (rt0 x hx) _).ne')
  have ez := intervalIntegral.integral_eq_sub_of_hasDerivAt der hgi
  rw [last,zero_sub] at ez
  have pt (x:ℝ) (hx:x∈Icc R T) :
      (-2*a)*g x ≤ x^(β+1)*(g x)^2+a^2*(x^(β+1))⁻¹ := by
    have pos:0<x^(β+1):=pow_pos (rp.trans_le hx.1) _
    apply (le_of_mul_le_mul_right _ pos)
    have qu : a^2*(x^(β+1))⁻¹*x^(β+1)=a^2:=by field_simp
    rw [add_mul,qu]
    nlinarith only [sq_nonneg ((x^(β+1))*g x + a)]
  have it:=intervalIntegral.integral_mono_on rt (hgi.const_mul (-2*a))
    (hec.intervalIntegrable.add (hres.intervalIntegrable.const_mul (a^2))) pt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hec.intervalIntegrable
      (hres.intervalIntegrable.const_mul (a^2)),intervalIntegral.integral_const_mul,ez,
      radial_resistance β bp rp rt] at it
  have ineq:((R^β)⁻¹-(T^β)⁻¹)/(β:ℝ) ≤ a⁻¹ := by
    calc
      _ ≤ (R^β)⁻¹/(β:ℝ) := div_le_div_of_nonneg_right
        (sub_le_self _ (inv_nonneg.mpr (pow_nonneg (rp.trans_le rt).le _))) (Nat.cast_nonneg β)
      _ = _ := by dsimp [a];ring
  have v:=mul_le_mul_of_nonneg_left ineq (sq_nonneg a)
  have cancel:a^2*a⁻¹=a:=by field_simp
  rw [cancel] at v
  have first' := mul_le_mul_of_nonneg_left first ap.le
  change a ≤ _
  nlinarith only [it,v,first']

#print axioms radial_resistance
#print axioms radial_ray_energy
end KiwiLean.S0003
