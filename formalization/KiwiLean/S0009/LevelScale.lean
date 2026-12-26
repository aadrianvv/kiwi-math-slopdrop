import KiwiLean.S0009.Levels
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! On logarithmically capped levels, single trial weights eventually
vanish while the absolute size of the witness gap tends to infinity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

variable {a : ℕ → ℝ} (p : ∀ i, 0 < a i) (h : ∀ᶠ n in atTop, a n ≤ log n)
include p h

lemma level_small : Tendsto (fun n => a n / √n) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have L : Tendsto (fun n : ℕ => log n / √n) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
      (Eventually.of_forall fun i => div_nonneg (p i).le (sqrt_nonneg _)) ?_
    exact h.mono fun _ e => div_le_div_of_nonneg_right e (sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_pos (p _) (by positivity)

lemma weights_bounded : ∃ K : ℝ, ∀ i, weight i (a i) ≤ K := by
  have H := ((level_small p h).mono_right nhdsWithin_le_nhds).pow 2
  obtain ⟨K,u⟩ := H.bddAbove_range
  refine ⟨K,fun i => ?_⟩
  have L := u (mem_range_self i)
  simpa only [div_pow,sq_sqrt (Nat.cast_nonneg _),weight] using L

lemma witness_gap : Tendsto (fun i : ℕ => √i / a i) atTop atTop := by
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp (level_small p h)

end KiwiLean.S0009
