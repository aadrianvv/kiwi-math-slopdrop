import KiwiLean.R033.ClippedOneDensity
import KiwiLean.R033.WindowChainBridge
import KiwiLean.R033.SectionFacade
import KiwiLean.R033.SparseWeightReady
/-! Unconditional native input for all original shared-mark Kac posterior estimates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem true_density_witness (F:FBM.{0} (1/2)):
    ∃W:ℝ→F.Ω→ℝ,(∀q,0<q→Measurable (W q) ∧ ∀z,0≤W q z) ∧
       (∀j:ℕ,∃C:ℝ,0<C ∧ ∀q:ℝ,0<q→Integrable (fun z=>W q z^j) F.μ ∧ (∫z,W q z^j ∂F.μ)≤C) ∧ ClippedOneDom F W:=
  true_clipped_one_density F window_chain_ready (light_section_rates (by norm_num)) (sparse_weight_ready F)
#print axioms true_density_witness
end KiwiLean.R033
