import KiwiLean.R007.PositiveGridReference
import KiwiLean.R007.PhysicalGridTransfer
/-! Return the continuum comparison to its original physical cutoff. This is the survival probability for the literal difference of two independent physical white-noise integrals with weight min(1,k/x)/(2√k); the cutoff goes to infinity in the original scale. No assertion about unapproximated Boltzmann arrays is made. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem physical_reference_equivalent {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    PhysicalPersistence J := physical_of_positive_grid law (positive_grid_reference law)
end KiwiLean.R007.Gaussian
