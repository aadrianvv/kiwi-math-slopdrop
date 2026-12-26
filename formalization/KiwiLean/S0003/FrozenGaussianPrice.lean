import KiwiLean.S0003.FrozenTransposeGaussian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! An actual integrable price for the frozen Gaussian defect. Polynomial
moments in the rescaled displacement cost a fixed Gaussian factor, not a
second negative power of time. The Laplace-time norm therefore decays
like lambda^(-1/2). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real MeasureTheory Set
open scoped ENNReal

theorem frozen_polynomial_budget {a:ℝ} (ap:0<a):
    ∃C:ℝ,0<C ∧ ∀r:ℝ,0≤r→(1+r+r^3)*exp (-a*r^2)≤C*exp (-(a/2)*r^2):=by
  refine ⟨3+16/a^2,by positivity,?_⟩
  intro r rp
  let s:=a*r^2/2
  have sp:0≤s:=by dsimp only [s];positivity
  have h0:1≤exp s:=Real.one_le_exp sp
  have h1:=Real.pow_div_factorial_le_exp s sp 2
  norm_num at h1
  have h4:r^4≤(8/a^2)*exp s:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ap)]
    dsimp only [s] at h1
    nlinarith only [h1]
  have poly:1+r+r^3≤3+2*r^4:=by
    rcases le_or_gt r 1 with h|h
    · have h':r^3≤1:=by simpa only [one_pow] using pow_le_pow_left₀ rp h 3
      linarith [sq_nonneg (r^2),pow_mul r 2 2]
    · have q:r≤r^4:=by convert pow_le_pow_right₀ h.le (show 1≤(4:ℕ) by decide) using 1;simp
      have q':r^3≤r^4:=pow_le_pow_right₀ h.le (by decide)
      linarith
  have p:1+r+r^3≤(3+16/a^2)*exp s:=calc
    _ ≤ 3+2*r^4 := poly
    _ ≤ 3*exp s+2*((8/a^2)*exp s) := by linarith only [h4,h0]
    _ = _ := by ring
  have e: exp s*exp (-a*r^2)=exp (-(a/2)*r^2):=by rw [←Real.exp_add];congr 1;dsimp only [s];ring
  calc
    _ ≤ ((3+16/a^2)*exp s)*exp (-a*r^2):=mul_le_mul_of_nonneg_right p (exp_pos _).le
    _ = _ := by rw [mul_assoc,e]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem exact_frozen_source_change (S:E→E→ℝ) (x:E) {r:ℝ} (rp:0<r):
    (∫y:E,((r^Module.finrank ℝ E)⁻¹*S y (r⁻¹ • (y-x))))=∫z:E,S (x+r • z) z:=by
  let F:=fun y:E=>S y (r⁻¹ • (y-x))
  have C:=Measure.integral_comp_smul_of_nonneg (volume:Measure E) (fun u:E=>F (x+u)) r (hR:=rp.le)
  change (∫z:E,F (x+r • z))=(r^Module.finrank ℝ E)⁻¹*(∫u:E,F (x+u)) at C
  rw [integral_add_left_eq_self F x] at C
  rw [integral_const_mul,←C]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z=>by dsimp only [F];rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ rp.ne',one_smul])

theorem exact_gaussian_defect_clock {a:ℝ} (ap:0<a):
    (∫t:ℝ in Ioi 0,t^(-(1/2:ℝ))*exp (-(a*t)))=(1/a)^(1/2:ℝ)*Real.sqrt π:=by
  rw [show -(1/2:ℝ)=1/2-1 by norm_num,Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ap,Real.Gamma_one_half_eq]

#print axioms frozen_polynomial_budget
#print axioms exact_frozen_source_change
#print axioms exact_gaussian_defect_clock
end KiwiLean.S0003

