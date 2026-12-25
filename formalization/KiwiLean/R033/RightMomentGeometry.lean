import KiwiLean.R033.MarkBudget
import KiwiLean.R033.ProfileConvolution
import Mathlib.Analysis.Real.Sqrt
/-! Width normalization makes all logarithmic dyadic scale factors
concentrate near the right endpoint, without a logarithmic loss. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset

theorem right_weight_tail {R:ℝ}{i n:ℕ}(H:(2:ℝ)^n≤R)(j:i<n):
    sqrt (2*(2:ℝ)^i)/sqrt R≤(9/10:ℝ)^shellGap i (n-1):=by
  have E:shellGap i (n-1)=n-1-i:=by unfold shellGap;omega
  rw [E,←Real.sqrt_div (by positivity)]
  let d:ℝ:=(9/10:ℝ)^(n-1-i)
  have dn:0≤d:=pow_nonneg (by norm_num) _
  have du:d≤1:=pow_le_one₀ (by norm_num : (0:ℝ)≤9/10) (by norm_num : (9/10:ℝ)≤1)
  have C:=Real.sqrt_le_sqrt (physical_width_ratio H j)
  have W:sqrt (d^4)=d^2:=by rw [show d^4=(d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  exact C.trans (W.le.trans (by nlinarith only [dn,du,mul_nonneg dn (sub_nonneg.mpr du)]))
theorem right_moment_convolution {p:ℝ}(p0:0≤p):
    ∃A:ℝ,0≤A ∧ ∀{R:ℝ}{n:ℕ},(2:ℝ)^n≤R→
      (∑i∈range n,sqrt (2*(2:ℝ)^i)/sqrt R/((i:ℝ)+1)^p)≤A/(((n-1:ℕ):ℝ)+1)^p:=by
  obtain ⟨A,a,H⟩:=mesh_poly_convolution (ρ:=9/10) p0 (by norm_num) (by norm_num)
  refine ⟨A,a,?_⟩
  intro R n rn
  apply (Finset.sum_le_sum (g:=fun i=>(9/10:ℝ)^shellGap i (n-1)/((i:ℝ)+1)^p) ?_).trans (H n (n-1))
  intro i hi
  exact div_le_div_of_nonneg_right (right_weight_tail rn (mem_range.mp hi)) (rpow_nonneg (by positivity) _)
#print axioms right_moment_convolution
end KiwiLean.R033
