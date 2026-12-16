import KiwiLean.R189.StableMinima
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# R189: selection of a primitive plane of minimum slope

PROOF.md §4 minimizes covolume^(1/rank) over all nonzero primitive
sublattices. The fixed-rank minimum is already attained. There are
finitely many eligible ranks, and the whole ambient plane is eligible
in positive rank. No claim about the next quotient has been made here.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.StableMinima

namespace KiwiLean.R189.MinimumSlope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The whole ambient plane is primitive; its lattice span is all of
that plane by the original full-span hypothesis. -/
def topPrimitivePlane (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    PrimitivePlane L := by
  refine ⟨⊤, ?_⟩
  apply ZLattice.comap_span_top ℝ L (IsZLattice.span_top (K := ℝ) (L := L))
  rw [Submodule.range_subtype]
  exact Set.subset_univ _

theorem primitiveCovolume_pos (L : Submodule ℤ E) [DiscreteTopology L] (P : PrimitivePlane L) :
    0 < primitiveCovolume L P := by
  let : MeasurableSpace P.1 := borel P.1
  let : BorelSpace P.1 := ⟨rfl⟩
  exact ZLattice.covolume_pos (latticeIn L P.1) volume

/-- The dimension-normalized slope from PROOF.md §4. We only
minimize this quantity at positive rank. -/
def normalizedSlope (L : Submodule ℤ E) (P : PrimitivePlane L) : ℝ :=
  primitiveCovolume L P ^ (1 / (finrank ℝ P.1 : ℝ))

theorem normalizedSlope_pow_eq_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (positive : 0 < finrank ℝ P.1) :
    normalizedSlope L P ^ finrank ℝ P.1 = primitiveCovolume L P := by
  have rankNonzero : (finrank ℝ P.1 : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [normalizedSlope, ← Real.rpow_mul_natCast (primitiveCovolume_pos L P).le,
    one_div, inv_mul_cancel₀ rankNonzero, Real.rpow_one]

/-- Select an actual nonzero primitive lattice with least normalized
covolume. The only minimizations are finite: first among planes under
an initial covolume ceiling in each available rank, then over ranks. -/
theorem exists_minimum_slope_primitive_plane (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (dimensionPositive : 0 < finrank ℝ E) :
    ∃ P : PrimitivePlane L, 0 < finrank ℝ P.1 ∧
      ∀ Q : PrimitivePlane L, 0 < finrank ℝ Q.1 → normalizedSlope L P ≤ normalizedSlope L Q := by
  classical
  let availableRanks : Set ℕ :=
    {r | 0 < r ∧ Nonempty (PrimitivePlaneOfRank L r)}
  have ranksFinite : availableRanks.Finite := by
    apply (Set.finite_Icc 1 (finrank ℝ E)).subset
    intro r hr
    obtain ⟨P⟩ := hr.2
    exact Set.mem_Icc.mpr ⟨hr.1, P.2 ▸ Submodule.finrank_le P.1.1⟩
  have : Finite availableRanks := ranksFinite.to_subtype
  let top := topPrimitivePlane L
  have topDimension : finrank ℝ top.1 = finrank ℝ E := finrank_top _ _
  let first : availableRanks :=
    ⟨finrank ℝ E, dimensionPositive, ⟨⟨top, topDimension⟩⟩⟩
  choose P minimal using
    (fun r : availableRanks => exists_min_covolume_primitive_rank L r.1 r.2.2)
  obtain ⟨best, _, bestSlope⟩ := Set.exists_min_image (Set.univ : Set availableRanks)
    (fun r => normalizedSlope L (P r).1) (Set.toFinite _) ⟨first, Set.mem_univ _⟩
  refine ⟨(P best).1, (P best).2.symm ▸ best.2.1, fun Q positive => ?_⟩
  let q : availableRanks := ⟨finrank ℝ Q.1, positive, ⟨⟨Q, rfl⟩⟩⟩
  have compare : normalizedSlope L (P q).1 ≤ normalizedSlope L Q := by
    unfold normalizedSlope
    rw [show finrank ℝ (P q).1.1 = finrank ℝ Q.1 from (P q).2]
    exact Real.rpow_le_rpow (primitiveCovolume_pos L (P q).1).le
      (minimal q ⟨Q, rfl⟩) (by positivity)
  exact (bestSlope q (Set.mem_univ _)).trans compare

/-- A least-slope inequality is equivalently a power lower bound at
the tested positive rank. This is the numerical form used by the
preimage-covolume step of the filtration. -/
theorem slope_power_le_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    {P Q : PrimitivePlane L} (QPositive : 0 < finrank ℝ Q.1)
    (compare : normalizedSlope L P ≤ normalizedSlope L Q) :
    normalizedSlope L P ^ finrank ℝ Q.1 ≤ primitiveCovolume L Q := by
  have nonnegative : 0 ≤ normalizedSlope L P := Real.rpow_nonneg (primitiveCovolume_pos L P).le _
  exact (pow_le_pow_left₀ nonnegative compare _).trans_eq
    (normalizedSlope_pow_eq_covolume L Q QPositive)

end KiwiLean.R189.MinimumSlope
