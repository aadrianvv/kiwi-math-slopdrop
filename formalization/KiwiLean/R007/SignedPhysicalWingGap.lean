import KiwiLean.R007.MixGaussianCells
import KiwiLean.R007.LowDyadicTransfer
/-! Correct orientation of the retained experiment. The Gaussian wall is
nonpositive whereas the canonical partition domination cuts are nonnegative.
Swap the names of the two physical wings *before* retaining; the ordinary
Gibbs pair law is invariant, the conditional wing law need not be. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.Switch.Low
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch

theorem decoded_signed_letter (v s:ℝ):rightWing (v,s)-leftWing (v,s)=Real.sqrt 2*v:=by
  change (s+v)/Real.sqrt 2-(s-v)/Real.sqrt 2=_
  rw [←sub_div]
  apply (div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2))).2
  rw [show Real.sqrt 2*v*Real.sqrt 2=(Real.sqrt 2)^2*v by ring,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

theorem reversal_preserves_boltz (q:Tilt)(m:ℕ):
    MeasurePreserving Prod.swap (pairLaw q m) (pairLaw q m):=by
  exact Measure.measurePreserving_swap

theorem reversed_low_gap {m:ℕ}(M:ℝ)(x y:Fin m→ℕ)(d:ℕ):
    lowGap M (y,x) d= - lowGap M (x,y) d:=by
  unfold lowGap
  push_cast
  ring

theorem white_gap_difference_sheet {m:ℕ}(v s:Fin m→ℝ)(d:ℕ):
    whiteGap (mixedPair (v,s)).1 (mixedPair (v,s)).2 d=
      Real.sqrt 2*(∑i:Fin m,cutW d i.val*v i):=by
  unfold whiteGap mixedPair
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  rw [decoded_signed_letter];ring

theorem true_positive_gap_error {m:ℕ}{M:ℝ}(mp:0<M)(x y:Fin m→ℕ)(v s:Fin m→ℝ)(d:ℕ):
    lowGap M (y,x) d+Real.sqrt 2*(∑i:Fin m,cutW d i.val*v i)=
      discrepancy mp 0 x (mixedPair (v,s)).1 d-discrepancy mp 0 y (mixedPair (v,s)).2 d:=by
  have E:=pair_discrepancy mp x y (mixedPair (v,s)).1 (mixedPair (v,s)).2 d
  rw [white_gap_difference_sheet] at E
  rw [reversed_low_gap]
  linarith only [E]
#print axioms reversal_preserves_boltz
#print axioms true_positive_gap_error
end KiwiLean.R007.BlockApprox
