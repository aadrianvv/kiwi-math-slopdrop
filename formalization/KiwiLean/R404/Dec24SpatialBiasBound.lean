import KiwiLean.R404.Dec24SpatialPathCore
import KiwiLean.R404.Dec24CommonStripWindow

/-! Any actual near-critical path has eventually bounded normalized bias,
and the two literal reference tilts fit the same normalization. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter OrdinaryArms
open scoped Topology

theorem NearCriticalSpatialPath.smallBias {lam : ℝ} (P : NearCriticalSpatialPath lam) :
    SmallBias (|lam|+1) P.p := by
  have H := P.parameter_limit.eventually (Ioo_mem_nhds
    (show lam-1<lam by linarith) (show lam<lam+1 by linarith))
  filter_upwards [H,P.parameter_eq,eventually_gt_atTop (0:ℝ)] with R h e hR
  change |(P.p R:ℝ)-1/2|≤(|lam|+1)*R^(-(3/4:ℝ))
  have hb : |P.parameter R|≤|lam|+1 := by
    apply abs_le.mpr
    constructor <;> linarith [h.1,h.2,neg_abs_le lam,le_abs_self lam]
  rw [e,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hR.le _)

theorem reference_smallBias {s : ℝ} (hs : s=1 ∨ s= -1) :
    SmallBias 1 (nearCriticalProbability s) := by
  filter_upwards [nearCriticalProbability_eventually_eq s,eventually_gt_atTop (0:ℝ)] with R e hR
  have h : |s|=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  change |(nearCriticalProbability s R:ℝ)-1/2| ≤ 1*R^(-(3/4:ℝ))
  rw [e,add_sub_cancel_left,abs_mul,h,abs_of_nonneg (Real.rpow_nonneg hR.le _)]

#print axioms NearCriticalSpatialPath.smallBias
#print axioms reference_smallBias
end KiwiLean.R404.Triangular
end
