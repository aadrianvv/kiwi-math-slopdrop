import KiwiLean.R193PolarSample
import KiwiLean.R193SectionLattice

/-!
# Discrete slicing: the moderate-volume lattice section

Apply the lattice-generation theorem to the actual section selected by the
polar sample, low-rank covering and collision argument. Neither quantitative
polar estimate is proved in this file.
-/

open MeasureTheory
open scoped ENNReal Pointwise

namespace KiwiLean.R193ModerateLattice

open R193UpperCollision (Space realGrid closedPolar centralSection LatticeSpanned)
open R193Minima (SpansWithLatticePoints initialMinimaProduct)
open R193PolarSample (moderate_volume_actual_slice_of_total_product_and_polar_volume)
open R193SectionLattice (centralSection_latticeSpanned)

/-- The moderate-volume hard-case argument returns an actual lattice
subspace of dimension `n-j`, not only a real central section. -/
theorem moderate_volume_lattice_slice_of_total_product_and_polar_volume {n : ℕ}
    (K : Set (Space n)) (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    {T : ℝ} (hT : 0 < T) (hvol : T ≤ (16 : ℝ)^n)
    (j : ℕ) (hj : 2 * j < n)
    (hAll : initialMinimaProduct (closedPolar K) n ≤ T^n)
    (hHard : (1 / 2 : ℝ)^n * T^j < initialMinimaProduct (closedPolar K) j)
    (hPolar : ENNReal.ofReal ((2 / T)^n) ≤ volume (closedPolar K)) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n - j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * T))^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨W, hW, _, hDim, hCount⟩ :=
    moderate_volume_actual_slice_of_total_product_and_polar_volume K hK hOrigin hSym hSpan
      hT hvol j hj hAll hHard hPolar
  exact ⟨centralSection W, centralSection_latticeSpanned hW, hDim, hCount⟩

end KiwiLean.R193ModerateLattice
