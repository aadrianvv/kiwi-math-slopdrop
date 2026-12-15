import KiwiLean.R193DiscreteSlicingLower
import KiwiLean.R193DyadicRefinement
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# R193 §3: topology and ambient covolume of the actual grid

The integer-linear range used in the restriction chain is the same
standard lattice whose covolume was computed in the crosspolytope
example. Pulling it back by the inclusion of a real subspace
preserves discreteness; whether it spans that subspace is separate.
-/

set_option autoImplicit false

open MeasureTheory

namespace KiwiLean.R193SectionLatticeTopology

open R193Dyadic (Space)

/-- The range model used by the upper argument and the span model
used by the lower example are the same actual lattice. -/
theorem standardGrid_range_eq_standardLattice (n : ℕ) :
    LinearMap.range (@R193Dyadic.realify n) = R193.standardLattice n := by
  ext x
  rw [R193.mem_standardLattice_iff]
  rfl

theorem discreteTopology_standardGrid (n : ℕ) :
    DiscreteTopology (LinearMap.range (@R193Dyadic.realify n)) := by
  rw [standardGrid_range_eq_standardLattice, R193.standardLattice]
  exact ZSpan.discreteTopology_pi_basisFun

/-- Ambient covolume one for the actual range model, not a new choice
of lattice associated to a selected subspace. -/
theorem covolume_standardGrid (n : ℕ) :
    ZLattice.covolume (LinearMap.range (@R193Dyadic.realify n)) = 1 := by
  rw [standardGrid_range_eq_standardLattice, R193.covolume_standardLattice]

/-- The actual section lattice is discrete even before its full-rank
property is known. This uses only the continuous injective inclusion. -/
theorem discreteTopology_standardGrid_comap {n : ℕ} (H : Submodule ℝ (Space n)) :
    DiscreteTopology (ZLattice.comap ℝ (LinearMap.range (@R193Dyadic.realify n)) H.subtype) := by
  let _ : DiscreteTopology (LinearMap.range (@R193Dyadic.realify n)) := discreteTopology_standardGrid n
  exact ZLattice.comap_discreteTopology ℝ _ continuous_subtype_val Subtype.val_injective

#print axioms standardGrid_range_eq_standardLattice
#print axioms covolume_standardGrid
#print axioms discreteTopology_standardGrid_comap

end KiwiLean.R193SectionLatticeTopology
