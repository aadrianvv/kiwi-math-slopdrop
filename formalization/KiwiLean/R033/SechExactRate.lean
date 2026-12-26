import KiwiLean.R033.GridRateUpper
import KiwiLean.R033.SechGridContinuum
import KiwiLean.R033.SechAbsoluteEquivalent
import KiwiLean.R033.IIDPrefactor

/-! Identification of the stationary rate and the positive normalized persistence limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem sech_exact_rate (G : PathLaw stationary) :
    HasRate G.samples G.μ (3/16) := by
  obtain ⟨β,br,rate⟩ := sech_rate_bracket G
  obtain ⟨C,cp,bound⟩ := sech_grid_continuum G
  have hi := sech_rate_upper_mesh G rate (by linarith [br.2]) cp bound
  have eq := le_antisymm hi (sech_rate_lower G rate)
  rwa [←eq]

theorem sech_exact_prefactor (G : PathLaw stationary) : SechPrefactor G (3/16) :=
  sech_prefactor G (sech_exact_rate G)

#print axioms sech_exact_rate
#print axioms sech_exact_prefactor
end KiwiLean.R033
