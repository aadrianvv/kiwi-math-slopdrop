import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Exact radial integral for the star-shaped upper test
u(r,θ) = min(1,(R(θ)/r)^β). Here g is the norm of the angular
derivative of R; outside the hole the squared radial and angular
terms after multiplying by r^(β+1) have the common power r^(-β-1).
This establishes the one-ray calculation, not yet the global smooth approximation. -/
namespace KiwiLean.S0003
open MeasureTheory Set
noncomputable section

def starRayEnergyDensity (β R g r : ℝ) : ℝ :=
  (β^2/2)*(R^(2*β)+R^(2*β-2)*g^2)*r^(-β-1)

theorem starRayEnergy_exact (β R g : ℝ) (hb : 0 < β) (hR : 0 < R) :
    ∫ r in Ioi R, starRayEnergyDensity β R g r =
      β/2*(R^β+R^(β-2)*g^2) := by
  unfold starRayEnergyDensity
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -β-1 < -1) hR]
  rw [show -β-1+1 = -β by ring]
  have h1 : R^(2*β)*R^(-β)=R^β := by
    rw [←Real.rpow_add hR]
    congr 1
    ring
  have h2 : R^(2*β-2)*R^(-β)=R^(β-2) := by
    rw [←Real.rpow_add hR]
    congr 1
    ring
  calc
    _ = β/2*(R^(2*β)*R^(-β)+R^(2*β-2)*R^(-β)*g^2) := by field_simp [hb.ne']
    _ = _ := by rw [h1,h2]

#print axioms starRayEnergy_exact
end
end KiwiLean.S0003
