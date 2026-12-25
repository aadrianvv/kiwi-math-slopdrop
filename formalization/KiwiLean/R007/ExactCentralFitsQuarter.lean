import KiwiLean.R007.ExactQuarterSplitGeometry
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Modal-square Durfee ranks contain the fixed quarter split. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
theorem central_quarter_fits {M:ℝ}(big:256≤M)(d:ℕ)(v:|loc M d|≤1):quarterSide M≤d:=by
  have mp:0<M:=by linarith
  have s0:0<sqrt M:=sqrt_pos.mpr mp
  have s16:16≤sqrt M:=by have P:=sqrt_le_sqrt big;norm_num at P;exact P
  have sq:=sq_sqrt mp.le
  have bound:sqrt M≤M/16:=by nlinarith only[mul_le_mul_of_nonneg_right s16 s0.le,sq]
  have low:-(1:ℝ)≤((d:ℝ)-M*SideCLT.b)/sqrt M:=(abs_le.mp v).1
  have R:-(1:ℝ)*sqrt M≤(d:ℝ)-M*SideCLT.b:=(le_div_iff₀ s0).mp low
  have pp:(1/2:ℝ)<SideCLT.b:=by unfold SideCLT.b;linarith only[log_two_gt_d9]
  have fit:(quarterSide M:ℝ)≤M/4:=Nat.floor_le (div_nonneg mp.le (by norm_num))
  exact_mod_cast (show (quarterSide M:ℝ)≤(d:ℝ) by nlinarith only[fit,R,bound,mul_lt_mul_of_pos_left pp mp,mp])
#print axioms central_quarter_fits
end KiwiLean.R007.BlockFourier.MacroBridge

