import KiwiLean.S0047.FiniteTripleTable
import KiwiLean.S0047.FiniteTripleSeeds

/-! All three-row labels outside the previously settled strip.
For distinct bottom rows use the lower gap. Equal bottom rows use
either the upper gap or one of the two rectangular seeds. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem triple_actual (s : Fin 49) (active : TripleIndex (stripIndex s))
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 3) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  obtain ⟨L,U,N,R⟩ := triple_data s active
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (2,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = (stripIndex s).val+10 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  have size : 32 ≤ (stripIndex s).val+10 := by unfold TripleIndex at active;omega
  by_cases low : μ.rowLen 2 < μ.rowLen 1
  · exact triple_transfer triple_lower le_rfl (by decide) L t height (by omega) (by omega) P
  by_cases high : μ.rowLen 1 + 3 ≤ μ.rowLen 0
  · exact triple_transfer triple_upper (by decide) le_rfl U t height (by omega) (by omega) P
  by_cases close : μ.rowLen 1 < μ.rowLen 0
  · rcases N with fit|⟨rem,short⟩
    · exact triple_transfer triple_near (by decide) le_rfl fit t height (by omega) (by omega) (by omega)
    omega
  rcases R (by omega) with fit|fit
  · exact triple_transfer triple_square_four le_rfl le_rfl fit t height (by omega) (by omega) (by omega)
  · exact triple_transfer triple_square_five le_rfl le_rfl fit t height (by omega) (by omega) (by omega)

#print axioms triple_actual
end
end KiwiLean.S0047.FiniteCore
