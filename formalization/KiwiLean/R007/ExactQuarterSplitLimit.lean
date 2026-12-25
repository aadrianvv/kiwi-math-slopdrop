import KiwiLean.R007.ExactQuarterSplitGeometry
import KiwiLean.R007.DurfeeShapeHalves
/-! Genuine deterministic quarter split at arbitrary positive growing
temperatures. All integer rounding disappears on the physical scale,
without selecting even or odd sides or perturbing the temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem quarter_split_asymptotic (M:ℕ→ℝ)(p:∀n,0<M n)(large:Tendsto M atTop atTop):
    Tendsto (fun n=>(quarterSide (M n):ℝ)/M n) atTop (𝓝 (1/4:ℝ)) ∧
    Tendsto (fun n=>quarterSide (M n)) atTop atTop ∧ ∀ᶠ n in atTop,(quarterSide (M n):ℝ)+1≤M n:=by
  constructor
  · apply SideCLT.tends_of_error (tendsto_const_nhds.div_atTop large : Tendsto (fun n=>(1:ℝ)/M n) atTop (𝓝 0))
    filter_upwards with n
    have hi:(quarterSide (M n):ℝ)≤M n/4:=Nat.floor_le (div_nonneg (p n).le (by norm_num))
    have lo:M n/4<(quarterSide (M n):ℝ)+1:=Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (p n)]
      field_simp [ne_of_gt (p n)]
      linarith only[lo]
    · rw [sub_le_iff_le_add,div_le_iff₀ (p n)]
      field_simp [ne_of_gt (p n)]
      linarith only[hi]
  · have F:=tendsto_nat_floor_atTop.comp (large.const_mul_atTop (by norm_num:0<(4:ℝ)⁻¹))
    refine ⟨?_,?_⟩
    · simpa only[quarterSide,Function.comp_def,div_eq_inv_mul] using F
    · filter_upwards [large.eventually_ge_atTop 2] with n big
      have K:(quarterSide (M n):ℝ)≤M n/4:=Nat.floor_le (div_nonneg (p n).le (by norm_num))
      linarith
#print axioms quarter_split_asymptotic
end KiwiLean.R007.BlockFourier.MacroBridge
