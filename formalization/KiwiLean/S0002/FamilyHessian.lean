import KiwiLean.S0002.BlendShapeCore
import KiwiLean.S0002.FamilyHessianUniform
namespace KiwiLean.S0002.FamilyHessian
open KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter Metric NormedSpace
open scoped Topology InnerProductSpace ContDiff
variable (G : ℝ×E→ℝ) (hG : ContDiff ℝ 2 G)
theorem blend_energy_uniform_strong : ∀ᶠ ε : ℝ in 𝓝 0,∀s∈Icc (0:ℝ) 1,∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t : ℝ ↦ energyAt (fun p ↦ blend p.1 p.2) ε s (u+t•v))) 0 :=
  energy_uniform_strong (fun p : ℝ×E=>blend p.1 p.2) blend_smooth

#print axioms blend_energy_uniform_strong
#print axioms hess_actual
#print axioms energy_uniform_strong
end
end KiwiLean.S0002.FamilyHessian
