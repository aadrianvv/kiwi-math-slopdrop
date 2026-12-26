import KiwiLean.S0003.MinimizingPotential
import KiwiLean.S0003.DualCapacity

/-! Equilibrium and duality from a gradient realization of the energy.
The positivity cone is stable under modifications of zero trace. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Set
open scoped RealInnerProductSpace
variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Q : Form F} {K : Submodule ℝ F}

theorem equilibrium_exists (D : F →ₗ[ℝ] H) (energy : ∀ f, Q.energy f = ‖D f‖^2)
    (complete : IsComplete (gradients Q K D)) (h : admissible Q K)
    (T : Trace Q K) (congr : ∀ f, T.positive f → ∀ g ∈ K, T.positive (f + g)) :
    ∃ e : Equilibrium Q K, e.trace = T := by
  obtain ⟨v,hv,mv,minim⟩ := minimizing_potential D energy complete h
  let L : F →ₗ[ℝ] ℝ := {
    toFun := fun f => ⟪D v, D f⟫
    map_add' := by intros;rw [map_add,inner_add_right]
    map_smul' := by intros;rw [map_smul,real_inner_smul_right];rfl }
  have expand (t : ℝ) (f : F) : Q.energy (v + t • f) =
      Q.energy v + 2*t*L f + t^2*Q.energy f := by
    rw [energy,map_add,norm_add_sq_real,← energy,← energy,Q.hom,
      map_smul,real_inner_smul_right]
    change _ = _ + 2*t*⟪D v, D f⟫ + _
    ring
  exact ⟨⟨T,congr,v,hv,mv,minim,L,expand⟩,rfl⟩

theorem green_duality (D : F →ₗ[ℝ] H) (energy : ∀ f, Q.energy f = ‖D f‖^2)
    (complete : IsComplete (gradients Q K D)) (h : admissible Q K)
    (T : Trace Q K) (congr : ∀ f, T.positive f → ∀ g ∈ K, T.positive (f + g))
    (pos : 0 < capacity Q K) :
    IsLeast (energyBounds T) ((obstacle T)⁻¹) := by
  obtain ⟨e,rfl⟩ := equilibrium_exists D energy complete h T congr
  rw [obstacle_eq _ h]
  exact ⟨e.attains pos, fun _ hb => e.lower_energy pos hb⟩

#print axioms green_duality
end KiwiLean.S0003.Rayleigh
