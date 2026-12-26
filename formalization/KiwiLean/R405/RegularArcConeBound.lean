import KiwiLean.R405.RegularArcLinearLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KiwiLean.R405
open Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cone chart's density singularity pulls back to the real parameter with
exactly the same integrable exponent. The regular derivative is used only
for the inverse-distance bound; the coefficient can vary by chart. -/
theorem regular_arc_cone_bound {γ : ℝ→E} {c : ℝ} {v : E} {ρ : ℝ→ℝ}
    (hv : HasDerivAt γ v c) (hn : v≠0) {B p : ℝ} (hB : 0≤B) (hp : p≤0)
    (hchart : ∀ᶠ t in 𝓝[≠] c, ‖ρ t‖≤B*‖γ t-γ c‖^p) :
    ∀ᶠ t in 𝓝[≠] c, ‖ρ t‖≤(B*(‖v‖/2)^p)*|t-c|^p := by
  have hpos : 0<‖v‖/2 := div_pos (norm_pos_iff.mpr hn) zero_lt_two
  have H : ∀ᶠ t in 𝓝[≠] c, (‖v‖/2)*|t-c|≤‖γ t-γ c‖ :=
    (regular_arc_lower hv hn).filter_mono (nhdsWithin_le_nhds : 𝓝[≠] c≤𝓝 c)
  filter_upwards [H,hchart,(show ({c}:Set ℝ)ᶜ ∈ 𝓝[≠] c from self_mem_nhdsWithin)] with t ht hρ htc
  have hne : t≠c := htc
  have hp0 : 0 < (‖v‖/2)*|t-c| := mul_pos hpos (abs_pos.mpr (sub_ne_zero.mpr hne))
  calc
    ‖ρ t‖ ≤ B*‖γ t-γ c‖^p := hρ
    _ ≤ B*((‖v‖/2)*|t-c|)^p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp0 ht hp) hB
    _ = _ := by rw [Real.mul_rpow hpos.le (abs_nonneg _)]; rw [mul_assoc]

#print axioms regular_arc_cone_bound
end
end KiwiLean.R405
