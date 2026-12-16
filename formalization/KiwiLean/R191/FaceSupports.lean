import KiwiLean.R191.FaceCounting
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! # R191: general position, face supports, and visible facets. -/

set_option autoImplicit false

open Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every sample of size d+1 forms an affine basis. -/
def SampleGeneralPosition (S : Finset E) : Prop :=
  ∀ B ⊆ S, B.card = finrank ℝ E + 1 → AffineIndependent ℝ (fun y : B => (y : E))

/-- The nonpositive slack u vanishes on precisely the points of A within S. -/
def ExposesOn (S A : Finset E) (u : E →ᵃ[ℝ] ℝ) : Prop :=
  (∀ z ∈ S, u z ≤ 0) ∧ (∀ z ∈ S, u z = 0 ↔ z ∈ A)

/-- Exposed faces on i+1 tight sample points. -/
noncomputable def faceSupports (S : Finset E) (i : ℕ) : Finset (Finset E) :=
  (S.powersetCard (i+1)).filter fun A => ∃ u, ExposesOn S A u

/-- Visible facets, recorded as d-subsets of the old sample. -/
noncomputable def visibleSupports (S : Finset E) (x : E) : Finset (Finset E) :=
  (S.powersetCard (finrank ℝ E)).filter fun A => ∃ u, ExposesOn S A u ∧ 0 < u x

theorem mem_faceSupports {S A : Finset E} {i : ℕ} :
    A ∈ faceSupports S i ↔ (A ⊆ S ∧ A.card = i+1) ∧ ∃ u, ExposesOn S A u := by
  rw [faceSupports, mem_filter, mem_powersetCard]

theorem mem_visibleSupports {S A : Finset E} {x : E} :
    A ∈ visibleSupports S x ↔
      (A ⊆ S ∧ A.card = finrank ℝ E) ∧ ∃ u, ExposesOn S A u ∧ 0 < u x := by
  rw [visibleSupports, mem_filter, mem_powersetCard]

end KiwiLean.R191
