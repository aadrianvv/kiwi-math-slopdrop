import KiwiLean.R033.ClockCutProfiles
import KiwiLean.R033.ContinuousMeshProfile
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Width-independent first moment of the Kac cut-height from ordinary
single-row conditional first moments. Conditioning can couple all of the
rows. The same constant works for every moving dyadic cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem dyad_cut_height_price {Y:Type*}[MeasurableSpace Y](W:Measure Y)(A:Set Y)
    (g:ℕ→Y→ℝ)(C:ℝ)(cp:0≤C)(N K:ℕ)(mg:∀i,i<N→Integrable (g i) W)
    (bounds:∀i,i<N→(∫z in A,g i z ∂W)/W.real A≤C):
    let u:=fun j:ℕ=>log 2+(j:ℝ)*log 2
    let r:=exp (-(log 2)/2)
    (∫z in A,cutHeight (range N) u (fun i=>g i z) (u K) ∂W)/W.real A
      ≤ C*(2*(1-r)⁻¹):=by
  let u:=fun j:ℕ=>log 2+(j:ℝ)*log 2
  let r:=exp (-(log 2)/2)
  have lp:0<log (2:ℝ):=log_pos (by norm_num)
  have rp:0<r:=exp_pos _
  have small:r<1:=exp_lt_one_iff.mpr (by linarith only [lp])
  have id(i:ℕ):exp (-|u i-u K|/2)=r^(shellGap i K):=by
    rw [show |u i-u K|=(shellGap i K:ℝ)*log 2 from mesh_abs_gap (log 2) (log 2) lp.le i K]
    dsimp only [r];rw [←exp_nat_mul];congr 1;ring
  change (∫z in A,∑i∈range N,g i z*exp (-|u i-u K|/2) ∂W)/W.real A≤_
  simp_rw [id]
  rw [integral_finsetSum _ (fun i hi=>(mg i (mem_range.mp hi)).integrableOn.mul_const _)]
  simp_rw [integral_mul_const]
  rw [Finset.sum_div]
  calc _ = ∑i∈range N,((∫z in A,g i z ∂W)/W.real A)*r^shellGap i K:=by
              apply sum_congr rfl;intro i _;ring
       _ ≤ ∑i∈range N,C*r^shellGap i K:=sum_le_sum
                (fun i hi=>mul_le_mul_of_nonneg_right (bounds i (mem_range.mp hi)) (pow_nonneg rp.le _))
       _ ≤ C*(2*(1-r)⁻¹):=by
              rw [←mul_sum]
              apply mul_le_mul_of_nonneg_left _ cp
              have P:=finite_gap_sum (fun j:ℕ=>pow_nonneg rp.le j) (summable_geometric_of_lt_one rp.le small) N K
              simpa only [tsum_geometric_of_lt_one rp.le small] using P
#print axioms dyad_cut_height_price
end KiwiLean.R033
