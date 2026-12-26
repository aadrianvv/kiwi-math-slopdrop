import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
/-! Genuine one-dimensional estimate on the half segment, with the
universal sharp scalar factor 1/2. This moving-endpoint parametrization
avoids integrating a singular full-length inverse Jacobian. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set intervalIntegral
open scoped Interval
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem half_segment_scalar (f g:ℝ→ℝ) (gc:Continuous g) (der:∀t,HasDerivAt f (g t) t):
    (f (1/2)-f 0)^2 ≤ (1/2:ℝ)*(∫t in (0:ℝ)..1/2,(g t)^2) :=by
  let a:=f (1/2)-f 0
  have h0:(0:ℝ)≤1/2:=by norm_num
  have gi:=gc.intervalIntegrable (μ:=volume) (0:ℝ) (1/2)
  have g2:=(gc.pow 2).intervalIntegrable (μ:=volume) (0:ℝ) (1/2)
  have ft:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>der t) gi
  have point (x:ℝ) (_:x∈Icc 0 (1/2:ℝ)):(4*a)*g x ≤ (g x)^2+(2*a)^2:=by
    nlinarith only [sq_nonneg (g x-2*a)]
  have it:=intervalIntegral.integral_mono_on h0 (gi.const_mul (4*a))
    (g2.add (intervalIntegrable_const (c:=(2*a)^2))) point
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add g2 intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,ft] at it
  dsimp only [a] at it
  simp only [Pi.pow_apply] at it
  nlinarith only [it]

def segmentRead (x y:H) (t:ℝ):H:=x+t • (y-x)

theorem half_segment_energy (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (x y:H):
    (F (segmentRead x y (1/2))-F x)^2 ≤ (1/2:ℝ)*‖y-x‖^2*
      (∫t in (0:ℝ)..1/2,‖D (segmentRead x y t)‖^2) :=by
  let h:=segmentRead x y
  let g:=fun t:ℝ=>(D (h t)) (y-x)
  have hc:Continuous h:=by unfold h segmentRead;fun_prop
  have gc:Continuous g:=(dc.comp hc).clm_apply continuous_const
  have hd' (t:ℝ):HasDerivAt h (y-x) t:=by
    change HasDerivAt (fun s:ℝ=>x+s • (y-x)) (y-x) t
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have main:=half_segment_scalar (fun t=>F (h t)) g gc (fun t=>(hd (h t)).comp_hasDerivAt t (hd' t))
  have g2:=(gc.pow 2).intervalIntegrable (μ:=volume) (0:ℝ) (1/2)
  have e2:=((dc.comp hc).norm.pow 2).intervalIntegrable (μ:=volume) (0:ℝ) (1/2)
  have pt (t:ℝ) (_:t∈Icc (0:ℝ) (1/2)): (g t)^2≤‖y-x‖^2*‖D (h t)‖^2:=by
    have q:= (D (h t)).le_opNorm (y-x)
    have z:|g t|≤‖D (h t)‖*‖y-x‖:=by simpa only [g,Real.norm_eq_abs] using q
    have sq:=sq_le_sq₀ (abs_nonneg (g t)) (mul_nonneg (D (h t)).opNorm_nonneg (norm_nonneg (y-x)))
    simpa only [sq_abs,mul_pow,mul_comm] using sq.mpr z
  have it:=intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1/2) g2 (e2.const_mul (‖y-x‖^2)) pt
  rw [intervalIntegral.integral_const_mul] at it
  simp only [Pi.pow_apply, Function.comp_apply, h] at it
  have z:h 0=x:=by simp [h,segmentRead]
  change (F (h (1/2))-F (h 0))^2≤_ at main
  rw [z] at main
  exact main.trans ((mul_le_mul_of_nonneg_left it (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring))

#print axioms half_segment_scalar
#print axioms half_segment_energy
end KiwiLean.S0003
