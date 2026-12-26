import Mathlib.MeasureTheory.Integral.Bochner.Set
import KiwiLean.R033.RightMomentGeometry
/-! Uniform conditional compact-end discrepancy cost for the actual
coefficient array given both sign constraints. The normalizer may decay
arbitrarily fast: the estimate remains relative, not additive. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real Finset
open scoped ENNReal
theorem conditional_weighted_budget {γ:ℝ}(g0:0≤γ):
    ∃K:ℝ,0≤K ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (A:Set Y)(D:ℕ→Y→ℝ), (∀i,Integrable (D i) W)→∀{C R:ℝ},0≤C→∀{n:ℕ},(2:ℝ)^n≤R→
    (∀i<n,((∫z in A,D i z ∂W)/W.real A)^2≤C/((i:ℝ)+1)^γ)→
    ((∫z in A,∑i∈range n,sqrt (2*(2:ℝ)^i)/sqrt R*D i z ∂W)/W.real A)
        ≤sqrt C*K/(((n-1:ℕ):ℝ)+1)^(γ/2):=by
  obtain ⟨K,kp,U⟩:=right_moment_convolution (show 0≤γ/2 by linarith)
  refine ⟨K,kp,?_⟩
  intro Y mY W hW A D I C R c0 n hr bounds
  have sqrtB (i:ℕ)(j:i<n): (∫z in A,D i z ∂W)/W.real A≤sqrt C/((i:ℝ)+1)^(γ/2):=by
    have B:=Real.le_sqrt_of_sq_le (bounds i j)
    calc _ ≤ sqrt (C/((i:ℝ)+1)^γ):=B
         _ = _ :=by
           rw [Real.sqrt_div c0]
           congr 1
           rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity:(0:ℝ)≤(i:ℝ)+1)]
           congr 1;ring
  let a:=fun i:ℕ=>sqrt (2*(2:ℝ)^i)/sqrt R
  rw [integral_finsetSum (range n) (fun i _=>(I i).integrableOn.const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_div]
  calc _ = ∑i∈range n,a i*((∫z in A,D i z ∂W)/W.real A):=by
             apply Finset.sum_congr rfl
             intro i _;ring
       _ ≤ ∑i∈range n,sqrt C*(a i/((i:ℝ)+1)^(γ/2)):=by
             apply Finset.sum_le_sum
             intro i hi
             exact (mul_le_mul_of_nonneg_left (sqrtB i (mem_range.mp hi)) (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).trans_eq (by ring)
       _ = sqrt C*(∑i∈range n,a i/((i:ℝ)+1)^(γ/2)):=(Finset.mul_sum ..).symm
       _ ≤ _ :=(mul_le_mul_of_nonneg_left (U hr) (sqrt_nonneg _)).trans_eq (by ring)
#print axioms conditional_weighted_budget
end KiwiLean.R033
