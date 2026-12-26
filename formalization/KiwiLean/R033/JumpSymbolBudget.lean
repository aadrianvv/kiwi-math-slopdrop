import KiwiLean.R033.JumpSymbolGap
import KiwiLean.R033.TraceBudget
import KiwiLean.R033.JumpSymbolError

/-! A uniform integrable bound and pointwise convergence on positive frequencies. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jumpSymbol_cont {h : ℝ} (hp : 0 < h) : Continuous (jumpSymbol h) := by
  unfold jumpSymbol
  refine continuous_tsum (fun i => by fun_prop) (jumpWeight_sum hp).summable ?_
  intro i x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpWeight_pos hp _)]
  exact mul_le_of_le_one_right (jumpWeight_pos hp _).le (abs_cos_le_one _)

theorem jumpSymbol_abs {h : ℝ} (hp : 0 < h) (s : ℝ) : |jumpSymbol h s| ≤ 1 := by
  have cmp (i : ℤ) := abs_le.mp (show |jumpWeight h i.natAbs * cos ((i:ℝ)*h*s)| ≤
      jumpWeight h i.natAbs by
    rw [abs_mul,abs_of_pos (jumpWeight_pos hp _)]
    exact mul_le_of_le_one_right (jumpWeight_pos hp _).le (abs_cos_le_one _))
  have hs := (jumpSymbol_summable hp s).hasSum
  exact abs_le.mpr ⟨hasSum_le (fun i => (cmp i).1) (jumpWeight_sum hp).neg hs,
    hasSum_le (fun i => (cmp i).2) hs (jumpWeight_sum hp)⟩

def truncTrace (h : ℝ) : ℝ → ℝ :=
  (Iic (π/h)).indicator (fun s => traceRemainder (jumpSymbol h s))

theorem truncTrace_meas {h : ℝ} (hp : 0 < h) : Measurable (truncTrace h) := by
  refine Measurable.indicator ?_ measurableSet_Iic
  have m := (jumpSymbol_cont hp).measurable
  exact ((measurable_const.sub m).log.neg).sub m

theorem truncTrace_bound {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1) :
    ∀ᵐ s ∂volume.restrict (Ioi 0), ‖truncTrace h s‖ ≤ traceBudget s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have sp : 0 < s := hs
  by_cases e : s ∈ Iic (π/h)
  · rw [truncTrace,indicator_of_mem e,Real.norm_eq_abs]
    rcases le_total s 1 with lo|hi
    · exact traceBudget_low sp lo (jumpSymbol_abs hp s) (jumpSymbol_gap hp h1 sp lo)
    exact traceBudget_high hi (jumpSymbol_decay hp sp ((le_div_iff₀' hp).mp e))
  rw [truncTrace,indicator_of_notMem e,norm_zero]
  exact le_trans (by positivity) (traceBudget_base sp)

theorem jumpSymbol_limit (s : ℝ) :
    Tendsto (fun h => jumpSymbol h s) (𝓝[>] 0) (𝓝 ((cosh (π*s))⁻¹)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim : Tendsto (fun h : ℝ => h * |s|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))).mul_const |s|
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.dist_eq]
  exact jumpSymbol_error hh s

#print axioms truncTrace_bound
#print axioms jumpSymbol_limit
end KiwiLean.R033
