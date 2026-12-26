import KiwiLean.R033.JumpSymbolBudget
import KiwiLean.R033.SechRemainder

/-! Dominated convergence for the logarithmic trace after subtracting the first Fourier coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem truncTrace_limit {s : ℝ} (sp : 0 < s) :
    Tendsto (fun h => truncTrace h s) (𝓝[>] 0) (𝓝 (traceRemainder (cosh (π*s))⁻¹)) := by
  have pos : 0 < 1 - (cosh (π*s))⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_cosh.mpr (by positivity)))
  have lim := jumpSymbol_limit s
  refine (((lim.const_sub 1).log pos.ne').neg.sub lim).congr' ?_
  have id : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,id.eventually (gt_mem_nhds (by positivity : 0 < π/s))]
    with h hp hs
  have hh : h < π/s := hs
  exact (indicator_of_mem (show s ∈ Iic (π/h) from
    (le_div_iff₀' (show 0 < h from hp)).mpr ((lt_div_iff₀ sp).mp hh).le)
    (fun s => traceRemainder (jumpSymbol h s))).symm

theorem jump_remainder_limit :
    Tendsto (fun h => ∫ s in Ioi (0:ℝ), truncTrace h s) (𝓝[>] 0) (𝓝 (3*π/8 - 1/2)) := by
  rw [←sech_remainder_mass]
  refine tendsto_integral_filter_of_dominated_convergence traceBudget ?_ ?_ traceBudget_int ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh using (truncTrace_meas hh).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with h hh h1 using truncTrace_bound hh (le_of_lt h1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using truncTrace_limit hs

#print axioms jump_remainder_limit
end KiwiLean.R033
