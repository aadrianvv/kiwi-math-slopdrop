module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace KiwiLean.P1a

theorem convex_affine_strict_halfspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ᵃ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x | c < f x} :=
  (convex_Ioi c).affine_preimage f

/-- A strict power-diagram labeling gives disjoint closed hulls,
without a general-position assumption. -/
theorem strict_power_cells_disjoint {V P : Type*} [AddCommGroup V] [Module ℝ V]
    (cells : P → Finset V) (score : P → V →ᵃ[ℝ] ℝ)
    (h : ∀ l m : P, l ≠ m → ∀ x ∈ cells l, score m x < score l x) :
    ∀ l m : P, l ≠ m →
      Disjoint (convexHull ℝ (cells l : Set V)) (convexHull ℝ (cells m : Set V)) := by
  intro l m hne
  let f := score l-score m
  have HL : convexHull ℝ (cells l : Set V) ⊆ {x | 0 < f x} := by
    refine convexHull_min (fun x hx => ?_) (convex_affine_strict_halfspace f 0)
    change 0 < score l x-score m x
    exact sub_pos.mpr (h l m hne x hx)
  let g := score m-score l
  have HM : convexHull ℝ (cells m : Set V) ⊆ {x | 0 < g x} := by
    refine convexHull_min (fun x hx => ?_) (convex_affine_strict_halfspace g 0)
    change 0 < score m x-score l x
    exact sub_pos.mpr (h m l hne.symm x hx)
  apply Set.disjoint_left.mpr
  intro x hxL hxM
  have H := HL hxL
  have J := HM hxM
  change 0 < score l x-score m x at H
  change 0 < score m x-score l x at J
  exact (sub_pos.mp H).asymm (sub_pos.mp J)

#print axioms strict_power_cells_disjoint
end KiwiLean.P1a
