import KiwiLean.R033.BulkSandwich
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! An explicit radius approaching one, with error O(m⁻²), below the
target persistence scale. This is a genuine iid four-window coupling;
the logarithmic boundary strips and removal of the small barrier still
have to be treated separately. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal ProbabilityTheory Topology
def bulkRadius (m:ℕ):ℝ:=exp (-(4*log (m:ℝ))/(m:ℝ))
theorem bulkRadius_pos (m:ℕ):0<bulkRadius m:=exp_pos _
theorem bulkRadius_le_one {m:ℕ} (hm:0<m):bulkRadius m≤1:=by
  apply exp_le_one_iff.mpr
  have H:1≤(m:ℝ):=by exact_mod_cast hm
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by norm_num) (log_nonneg H))) (Nat.cast_nonneg m)
theorem bulkRadius_pow {m:ℕ} (hm:0<m):(bulkRadius m)^m=((m:ℝ)^4)⁻¹:=by
  have M:0<(m:ℝ):=Nat.cast_pos.mpr hm
  rw [bulkRadius,←exp_nat_mul,show (m:ℝ)*(-(4*log (m:ℝ))/(m:ℝ))= -(4*log (m:ℝ)) by field_simp,exp_neg]
  congr 1
  calc exp (4*log (m:ℝ))=exp (log ((m:ℝ)^4)):=by rw [Real.log_pow];norm_num
       _ = _ := exp_log (pow_pos M 4)
theorem bulkRadius_error {m:ℕ} (hm:0<m) {A:ℝ} (hA:0≤A):
    2*((m:ℝ)+1)*A*(bulkRadius m)^m/((m:ℝ)⁻¹)≤4*A/(m:ℝ)^2:=by
  have M:0<(m:ℝ):=Nat.cast_pos.mpr hm
  have M1:(1:ℝ)≤m:=by exact_mod_cast hm
  rw [bulkRadius_pow hm]
  calc
    _ = (2*((m:ℝ)+1)*A)/(m:ℝ)^3:=by field_simp
    _ ≤ (4*(m:ℝ)*A)/(m:ℝ)^3:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [M1]) hA) (pow_nonneg M.le _)
    _ = _ :=by field_simp
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem concrete_iid_bulk_sandwich (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀j,Measurable (a j)) {m:ℕ} (hm:0<m) {A b:ℝ} (hA:0≤A)
    (integr:∀j,Integrable (a j) μ) (U:∀j,(∫ω,|a j ω| ∂μ)≤A):
    let q:=fun z=>μ.real ((fun ω i=>a i ω) ⁻¹' passSet m (bulkRadius m) z)
    let e:=4*A/(m:ℝ)^2
    q (b-(m:ℝ)⁻¹)^2-e≤μ.real (bulkE a m (2*m+1) (bulkRadius m) b) ∧
      μ.real (bulkE a m (2*m+1) (bulkRadius m) b)≤q (b+(m:ℝ)⁻¹)^2+e:=by
  have P:=iid_bulk_sandwich (b:=b) ind iid ma m (bulkRadius_pos m).le (bulkRadius_le_one hm)
    (inv_pos.mpr (Nat.cast_pos.mpr hm)) integr U
  have er:=bulkRadius_error hm hA
  dsimp only at P ⊢
  exact ⟨(sub_le_sub_left er _).trans P.1,by linarith only [P.2,er]⟩
#print axioms concrete_iid_bulk_sandwich
end KiwiLean.R033
