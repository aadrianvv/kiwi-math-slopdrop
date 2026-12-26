import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace KiwiLean.S0003
open scoped RealInnerProductSpace InnerProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Riesz solution in the completed energy space, for the L² source paired
against the bounded inclusion. The actual Sobolev inclusion is a separate input. -/
def weakEnergyInverse (T : E →L[ℝ] F) : F →L[ℝ] E := T.adjoint

def weakL2Resolvent (T : E →L[ℝ] F) : F →L[ℝ] F := T.comp (weakEnergyInverse T)

theorem weak_energy_identity (T : E →L[ℝ] F) (ρ : F) (v : E) :
    ⟪weakEnergyInverse T ρ,v⟫ = ⟪ρ,T v⟫ :=
  T.adjoint_inner_left v ρ

theorem weak_energy_unique (T : E →L[ℝ] F) (ρ : F) (u : E)
    (H : ∀ v : E, ⟪u,v⟫ = ⟪ρ,T v⟫) :
    u = weakEnergyInverse T ρ := by
  have E := H (u-weakEnergyInverse T ρ)
  rw [←weak_energy_identity T ρ (u-weakEnergyInverse T ρ)] at E
  have Z : ⟪u-weakEnergyInverse T ρ,u-weakEnergyInverse T ρ⟫ = 0 := by
    rw [inner_sub_left,E,sub_self]
  rw [real_inner_self_eq_norm_sq] at Z
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp Z))

theorem weak_resolvent_energy (T : E →L[ℝ] F) (ρ : F) :
    ⟪ρ,weakL2Resolvent T ρ⟫ = ‖weakEnergyInverse T ρ‖^2 := by
  change ⟪ρ,T (weakEnergyInverse T ρ)⟫ = _
  rw [←weak_energy_identity,real_inner_self_eq_norm_sq]

theorem weak_resolvent_symmetry (T : E →L[ℝ] F) (ρ σ : F) :
    ⟪ρ,weakL2Resolvent T σ⟫ = ⟪weakL2Resolvent T ρ,σ⟫ := by
  change ⟪ρ,T (weakEnergyInverse T σ)⟫ = ⟪T (weakEnergyInverse T ρ),σ⟫
  calc
    _ = ⟪weakEnergyInverse T ρ,weakEnergyInverse T σ⟫ := (weak_energy_identity T ρ _).symm
    _ = ⟪weakEnergyInverse T σ,weakEnergyInverse T ρ⟫ := real_inner_comm _ _
    _ = ⟪σ,T (weakEnergyInverse T ρ)⟫ := weak_energy_identity T σ _
    _ = _ := real_inner_comm _ _

theorem weak_energy_norm (T : E →L[ℝ] F) (ρ : F) :
    ‖weakEnergyInverse T ρ‖ ≤ ‖T‖*‖ρ‖ := by
  calc
    _ ≤ ‖weakEnergyInverse T‖*‖ρ‖ := (weakEnergyInverse T).le_opNorm ρ
    _ = _ := by unfold weakEnergyInverse; simp

#print axioms weak_energy_unique
#print axioms weak_resolvent_energy
#print axioms weak_resolvent_symmetry
end
end KiwiLean.S0003
