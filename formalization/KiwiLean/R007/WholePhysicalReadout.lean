import KiwiLean.R007.ExactPhysicalReadout
import KiwiLean.R007.PhysicalLogIsometry
import Mathlib.Order.Interval.Set.Disjoint
/-! Close the continuum side of the integer calculus. Summing the true
unit-cell white loadings gives exactly the normalized Gaussian reference in
the original paper, not a Riemann sum or another variable with similar
variance. This also fixes the factor sqrt(2k). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Finset MeasureTheory Real Set ProbabilityTheory KiwiLean.R007.BlockFourier KiwiLean.P4a.Isonormal

def physicalCellSum (k m:ℕ):Driving:=∑i∈range m,trueCappedCell k (i+1) (Nat.succ_pos i)

theorem physicalCellSum_ae (k m:ℕ):⇑(physicalCellSum k m)=ᵐ[volume]
    (Ioc (1:ℝ) ((m:ℝ)+1)).indicator (fun y=>min 1 ((k:ℝ)/y)):=by
  induction m with
  | zero=>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)] with x hx
    simp [physicalCellSum]
  | succ m ih=>
    rw [show physicalCellSum k (m+1)=physicalCellSum k m+trueCappedCell k (m+1) (Nat.succ_pos _) by
      unfold physicalCellSum;rw [sum_range_succ]]
    let y:ℝ:=(m:ℝ)+1
    have low:1≤y:=by dsimp only [y];linarith [Nat.cast_nonneg (α:=ℝ) m]
    have dis:Disjoint (Ioc 1 y) (Ioc y (y+1)):=Set.Ioc_disjoint_Ioc_of_le le_rfl
    have U:Ioc 1 y∪Ioc y (y+1)=Ioc 1 (y+1):=Set.Ioc_union_Ioc_eq_Ioc low (by linarith)
    filter_upwards [Lp.coeFn_add (physicalCellSum k m) (trueCappedCell k (m+1) (Nat.succ_pos _)),ih,
      true_cell_ae k (m+1) (Nat.succ_pos _)] with w h e c
    rw [h];change physicalCellSum k m w+trueCappedCell k (m+1) (Nat.succ_pos _) w=_
    rw [e,c]
    simp only [Nat.cast_add,Nat.cast_one,physicalCell]
    change (Ioc 1 y).indicator _ w+(Ioc y (y+1)).indicator _ w=(Ioc 1 (y+1)).indicator _ w
    rw [←U,Set.indicator_union_of_disjoint dis]

theorem physical_reference_is_cell_sum (m k:ℕ)(kp:0<k):
    physicalLoad (log ((m:ℝ)+1)) (log (k:ℝ))=
      (1/Real.sqrt (2*(k:ℝ))) • physicalCellSum k m:=by
  have K:0<(k:ℝ):=by exact_mod_cast kp
  have M:0<(m:ℝ)+1:=by positivity
  apply Lp.ext
  filter_upwards [physicalLoad_ae (log ((m:ℝ)+1)) (log (k:ℝ)),physicalCellSum_ae k m,
    Lp.coeFn_smul (1/Real.sqrt (2*(k:ℝ))) (physicalCellSum k m)] with y h c s
  rw [h,s]
  change physicalFun _ _ y=(1/Real.sqrt (2*(k:ℝ)))*(physicalCellSum k m) y
  rw [c];simp only [physicalFun,exp_log M]
  by_cases W:y∈Ioc (1:ℝ) ((m:ℝ)+1)
  · rw [indicator_of_mem W,indicator_of_mem W,physical_weight,exp_log K];ring
  · rw [indicator_of_notMem W,indicator_of_notMem W,mul_zero]

#print axioms physical_reference_is_cell_sum
end KiwiLean.R007.Gaussian
