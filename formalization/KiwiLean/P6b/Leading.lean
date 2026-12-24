import KiwiLean.P6b.SharpGraph
import KiwiLean.P6b.ExtremalScale

/-! The leading theorems in the open density branches. This module
does not state the separate exact lattice-phase or reciprocal formulas. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Extremes Finset Filter Real
open scoped Topology
noncomputable section

theorem leading_extremal_scales {t : ℕ} {H : ℝ → ℝ} {p : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
       plusRatio t H p n ∈ Set.Icc c C ∧ minusRatio t H p n ∈ Set.Icc c C) ∧
    limsup (plusRatio t H p) atTop ≤ 1 ∧ 1 ≤ liminf (minusRatio t H p) atTop :=
  extremal_scales h ht hl hu (sharp_graph_volume h ht hl hu)

#print axioms leading_extremal_scales
end
end KiwiLean.P6b
