import KiwiLean.R007.ExactMacroActualFDD
/-! Genuine single-test characteristic convergence for every original
late Gibbs wing on a fixed positive physical range.  The variance is
a computed integral and the increasing means have already been
centered at their true values. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

theorem scalar_late_char {a b:ℝ}(ap:0<a)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (w n)) atTop (𝓝 b))(ab:a≤b)(f:ℝ→ℝ)(fc:Continuous f):
    Tendsto (fun n=>∫z,phase (centeredStatistic (@rawRates (w n) (M n) (P n) (L n)) (scalarRecord (M n) (L n) f) z)
      ∂blockLaw (@rawRates (w n) (M n) (P n) (L n))) atTop (𝓝 (exp (-(∫x in a..b,(f x)^2*wingDensity x)/2):ℂ)):=by
  obtain ⟨x,_,maximal⟩:=isCompact_Icc.exists_isMaxOn (show (Icc 0 (b+1)).Nonempty from ⟨0,le_rfl,by linarith⟩) fc.abs.continuousOn
  let C:=|f x|
  have cp:0≤C:=abs_nonneg _
  let c:=a/2
  have cz:0<c:=half_pos ap
  have D:0<1-exp (-c):=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr cz))
  have mon(n):Monotone (knot (M n) (L n)):=by
    intro i k ik;unfold knot;apply div_le_div_of_nonneg_right _ (P n).le
    have I:(i:ℝ)≤(k:ℝ):=by exact_mod_cast ik
    linarith only[I]
  have low:∀ᶠ n in atTop,c≤knot (M n) (L n) 0:=left.eventually (Ici_mem_nhds (half_lt_self ap))
  have high:∀ᶠ n in atTop,knot (M n) (L n) (w n)≤b+1:=right.eventually (Iic_mem_nhds (lt_add_one b))
  apply diffuse_direction_char (A:=(b+1)*C^2) _ _ (fun n=>C/sqrt (M n)) D
  · filter_upwards [low] with n hn;intro i
    rw [rawRates,boltzmann_success_as_exp]
    change 1-exp (-c)≤1-exp (-((((L n+i.val:ℕ):ℝ)+1)/(M n)))
    apply sub_le_sub_left;apply exp_le_exp.mpr;apply neg_le_neg
    have H:=hn.trans (mon n (Nat.zero_le (i.val+1)))
    unfold knot at H;push_cast at H ⊢;simpa only[add_assoc] using H
  · intro n;exact div_nonneg cp (sqrt_nonneg _)
  · filter_upwards [high] with n hn;intro i
    have H:=maximal (show knot (M n) (L n) (i.val+1)∈Icc 0 (b+1) from
       ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (P n).le,
       (mon n (Nat.succ_le_of_lt i.isLt)).trans hn⟩)
    rw [scalarRecord,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right H (sqrt_nonneg _)
  · exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp large)
  · filter_upwards [high] with n hn
    have W:(w n:ℝ)/M n≤b+1:=by
      refine le_trans ?_ hn;unfold knot;apply div_le_div_of_nonneg_right _ (P n).le
      linarith only[(Nat.cast_nonneg (L n):0≤(L n:ℝ))]
    convert mul_le_mul_of_nonneg_right W (sq_nonneg C) using 1
    rw [div_pow,sq_sqrt (P n).le];ring
  · exact physical_covariance_limit ap M P large L w left right ab f fc

#print axioms scalar_late_char
end KiwiLean.R007.BlockFourier.MacroBridge
