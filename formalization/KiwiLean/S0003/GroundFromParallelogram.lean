import KiwiLean.S0003.PolarizationFromParallelogram
import KiwiLean.S0003.GroundFromQuadraticMinimum

namespace KiwiLean.S0003.Rayleigh
open scoped RealInnerProductSpace
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Attained genuine Rayleigh minimum plus actual nonnegative homogeneous
parallelogram energy yields the required weak ground-state expansion. No
operator domain, spectral decomposition, or L² continuity of the energy is
assumed. -/
def ground_of_parallelogram_minimum (Q : Form F) (K : Submodule ℝ F) (φ : F)
    (hφ : φ∈K) (hmass : ‖φ‖^2=Q.V)
    (hfirst : Q.energy φ=bottom Q K*Q.V)
    (hpara : ∀ f g : F,Q.energy (f+g)+Q.energy (f-g)=2*Q.energy f+2*Q.energy g)
    (hmean : ∀ f,⟪Q.one,f⟫=Q.V*Q.mean f) : Ground Q K :=
  ground_of_quadratic_minimum Q K φ hφ hmass hfirst
    (fun f _ g _ t => energy_quadratic_expansion Q.energy Q.hom hpara Q.nn f g t) hmean

#print axioms ground_of_parallelogram_minimum
end
end KiwiLean.S0003.Rayleigh
