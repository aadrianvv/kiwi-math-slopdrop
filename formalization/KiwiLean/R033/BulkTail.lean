import KiwiLean.R033.GaussianTransforms
import Mathlib.MeasureTheory.Measure.Real
/-! Genuine iid bulk coupling does not require the coefficients to be
Gaussian. Truncating at the midpoint uniformly on both signs costs at most
a geometric tail times a random L¹ envelope. The bound is additive and
remains useful compared with polynomially rare persistence probabilities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
def tailSize (m:ℕ) (u:ℕ→ℝ):ℝ:=∑j∈range (m+1),|u (m+j)|
theorem tailSize_nonneg (m:ℕ) (u:ℕ→ℝ):0≤tailSize m u:=sum_nonneg (fun _ _=>abs_nonneg _)
theorem midpoint_osc (m:ℕ) (u:ℕ→ℝ) {x ρ:ℝ} (hx:|x|≤ρ) (hr:ρ≤1):
    |(kac (2*m+1) u).eval x-(kac m u).eval x|≤ρ^m*tailSize m u:=by
  rw [kac_eval,kac_eval,show 2*m+1=m+(m+1) by omega,sum_range_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs (fun j=>u (m+j)*x^(m+j)) (range (m+1))).trans ?_
  unfold tailSize;rw [mul_sum];apply sum_le_sum;intro j _
  rw [abs_mul,abs_pow,mul_comm (ρ^m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [pow_add]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) (hx.trans hr))).trans
    (pow_le_pow_left₀ (abs_nonneg _) hx m)
def reversed (n:ℕ) (u:ℕ→ℝ):ℕ→ℝ:=fun j=>u (revIndex n j)
def pairTail (m:ℕ) (ρ:ℝ) (u:ℕ→ℝ):ℝ:=ρ^m*(tailSize m u+tailSize m (reversed (2*m) u))
theorem pairTail_nonneg (m:ℕ) {ρ:ℝ} (hr:0≤ρ) (u:ℕ→ℝ):0≤pairTail m ρ u:=
  mul_nonneg (pow_nonneg hr m) (add_nonneg (tailSize_nonneg _ _) (tailSize_nonneg _ _))
theorem pairTail_majorizes (m:ℕ) (u:ℕ→ℝ) {x ρ:ℝ} (hx:|x|≤ρ) (hr:ρ≤1):
    |(kac (2*m+1) u).eval x-(kac m u).eval x|≤pairTail m ρ u ∧
    |(kac (2*m+1) (reversed (2*m) u)).eval x-(kac m (reversed (2*m) u)).eval x|≤pairTail m ρ u:=by
  have P:0≤ρ^m:=pow_nonneg ((abs_nonneg _).trans hx) _
  constructor
  · exact (midpoint_osc m u hx hr).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tailSize_nonneg _ _)) P)
  · exact (midpoint_osc m _ hx hr).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (tailSize_nonneg _ _)) P)
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
omit [IsProbabilityMeasure μ] in
theorem tailSize_integrable (m:ℕ) (I:∀j,Integrable (a j) μ):
    Integrable (fun ω=>tailSize m (fun i=>a i ω)) μ:=by
  apply integrable_finsetSum;intro j _;simpa only [Real.norm_eq_abs] using (I (m+j)).norm
omit [IsProbabilityMeasure μ] in
theorem tailSize_mean (m:ℕ) (I:∀j,Integrable (a j) μ) {A:ℝ} (U:∀j,(∫ω,|a j ω| ∂μ)≤A):
    (∫ω,tailSize m (fun i=>a i ω) ∂μ)≤((m:ℝ)+1)*A:=by
  unfold tailSize;rw [integral_finsetSum _ (fun j _=>by simpa only [Real.norm_eq_abs] using (I (m+j)).norm)]
  exact (sum_le_sum (g:=fun _=>A) (s:=range (m+1)) (fun j _=>U (m+j))).trans_eq (by simp [nsmul_eq_mul])
omit [IsProbabilityMeasure μ] in
theorem pairTail_probability (m:ℕ) {ρ δ A:ℝ} (hr:0≤ρ) (ep:0<δ)
    (I:∀j,Integrable (a j) μ) (U:∀j,(∫ω,|a j ω| ∂μ)≤A):
    μ.real {ω|δ≤pairTail m ρ (fun i=>a i ω)} ≤ 2*((m:ℝ)+1)*A*ρ^m/δ := by
  let R:=fun i=>a (revIndex (2*m) i)
  have f:=tailSize_integrable m I
  have g:=tailSize_integrable (a:=R) m (fun j=>I _)
  let Y:=fun ω=>pairTail m ρ (fun i=>a i ω)
  have integ:Integrable Y μ:=(f.add g).const_mul _
  have B:=mul_meas_ge_le_integral_of_nonneg (f:=Y) (ae_of_all _ fun ω=>pairTail_nonneg m hr _) integ δ
  have M:(∫ω,Y ω ∂μ)≤2*((m:ℝ)+1)*A*ρ^m:=by
    change (∫ω,ρ^m*((tailSize m (fun j=>a j ω))+(tailSize m (fun j=>R j ω))) ∂μ)≤_
    rw [integral_const_mul,integral_add f g]
    have V:=add_le_add (tailSize_mean m I U) (tailSize_mean (a:=R) m (fun j=>I _) (fun j=>U _))
    exact (mul_le_mul_of_nonneg_left V (pow_nonneg hr m)).trans_eq (by ring)
  apply (le_div_iff₀ ep).2
  rw [mul_comm];exact B.trans M
#print axioms pairTail_majorizes
#print axioms pairTail_probability
end KiwiLean.R033
