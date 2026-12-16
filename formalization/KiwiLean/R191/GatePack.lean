module

public import KiwiLean.R191.EfronStein

/-!
# R191: local gate and tip cells

One cell for each of the d base points, another for the rear point, and
two alternative positions of the test point. All masses refer to the
sampling measure itself.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory

namespace KiwiLean.R191

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C : Set E} {d m : ℕ} {u : ℝ}

/-- The gate indexed by none contains the rear point. -/
structure GatePack (μ : Measure E) (C : Set E) (d : ℕ) (u : ℝ) where
  gate : Option (Fin d) → Set E
  plus : Set E
  minus : Set E
  measurable_cap : MeasurableSet C
  measurable_gate : ∀ i, MeasurableSet (gate i)
  measurable_plus : MeasurableSet plus
  measurable_minus : MeasurableSet minus
  gate_sub : ∀ i, gate i ⊆ C
  plus_sub : plus ⊆ C
  minus_sub : minus ⊆ C
  gate_disjoint : Pairwise (fun i j => Disjoint (gate i) (gate j))
  plus_gate : ∀ i, Disjoint plus (gate i)
  minus_gate : ∀ i, Disjoint minus (gate i)
  tips_disjoint : Disjoint plus minus
  gate_mass : ∀ i, u ≤ μ.real (gate i)
  plus_mass : u ≤ μ.real plus
  minus_mass : u ≤ μ.real minus

namespace GatePack

variable (P : GatePack μ C d u)

/-- One designated index in each gate; every other point outside C. -/
def assignment (σ : Option (Fin d) ↪ Fin m) : Set (Fin m → E) :=
  {y | (∀ i, y (σ i) ∈ P.gate i) ∧ ∀ j, j ∉ Set.range σ → y j ∉ C}

/-- The occupancy event for the old sample. -/
def occupied (y : Fin m → E) : Prop :=
  ∃ σ : Option (Fin d) ↪ Fin m, y ∈ P.assignment σ

theorem occupied_points {y : Fin m → E} (h : P.occupied y) :
    ∃ g : Option (Fin d) → E, (∀ i, g i ∈ P.gate i) ∧ Set.range g ⊆ Set.range y ∧
      ∀ z ∈ Set.range y, z ∈ Set.range g ∨ z ∉ C := by
  obtain ⟨σ,hσ,hout⟩ := h
  refine ⟨y ∘ σ,hσ,Set.range_comp_subset_range _ _,?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : j ∈ Set.range σ
  · obtain ⟨i,rfl⟩ := hj
    exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (hout j hj)

end GatePack

end KiwiLean.R191
