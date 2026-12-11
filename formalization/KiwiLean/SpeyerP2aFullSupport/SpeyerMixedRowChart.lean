module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedIntegralRows
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℝ V]

def rowsApply (a : J → V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] (J → ℝ) where
  toFun x j := a j x
  map_add' x y := by funext j; exact map_add (a j) x y
  map_smul' t x := by funext j; exact map_smul (a j) t x

theorem measure_chart_bij [FiniteDimensional ℝ V] (a : J → V →ₗ[ℝ] ℝ)
    (hi : LinearIndependent ℝ a)
    (hk : ∀ d : V, (∀ j, a j d=0) → d=0) :
    Function.Bijective (rowsApply a) := by
  have H : Function.Injective (rowsApply a) := by
    intro x y he
    apply sub_eq_zero.mp
    apply hk
    intro i
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  have he : Module.finrank ℝ V = Module.finrank ℝ (J → ℝ) := by
    have H₁ := LinearMap.finrank_le_finrank_of_injective H
    have H₂ := hi.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq] at H₂
    rw [Module.finrank_fintype_fun_eq_card] at H₁ ⊢
    exact le_antisymm H₁ H₂
  exact ⟨H,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp H⟩

noncomputable def measureChart [FiniteDimensional ℝ V] (a : J → V →ₗ[ℝ] ℝ)
    (hi : LinearIndependent ℝ a) (hk : ∀ d : V, (∀ j, a j d=0) → d=0) :
    V ≃ₗ[ℝ] (J → ℝ) := LinearEquiv.ofBijective (rowsApply a) (measure_chart_bij a hi hk)

@[simp] theorem measureChart_apply [FiniteDimensional ℝ V] (a : J → V →ₗ[ℝ] ℝ)
    (hi : LinearIndependent ℝ a) (hk : ∀ d : V, (∀ j, a j d=0) → d=0) (d : V) (j : J) :
    measureChart a hi hk d j = a j d := rfl

#print axioms measure_chart_bij
end KiwiLean.Speyer.Structure.Cells
