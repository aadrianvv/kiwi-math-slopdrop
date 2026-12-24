import KiwiLean.S0047.FourRowCoverage
import KiwiLean.S0047.AllLargeTwoRowBoundary
import KiwiLean.S0047.StaircaseFourAll
import KiwiLean.S0047.RectangleTwelveLow
/-! Exact signed support of every output with at most four rows on the
particular self-conjugate large witness in every degree n≥65. -/
namespace KiwiLean.S0047
open OAI.Saxl

theorem all_large_four_row_boundary (n : ℕ) (hn : 65≤n) {μ : YoungDiagram}
    (t : Tableau n μ) (hr : μ.colLen 0≤4) :
    0 < signedMultiplicity (largeTableau n hn) t true ∧
      (0 < signedMultiplicity (largeTableau n hn) t false ↔ 3≤μ.colLen 0 ∨ 3≤μ.rowLen 1) := by
  by_cases h : μ.colLen 0≤2
  · obtain ⟨hp,hm⟩ := all_large_two_row_boundary n hn t h
    exact ⟨hp,hm.trans (or_iff_right (by omega)).symm⟩
  have H := Shape.finite_four_rows (fun {ν} r hh a => by
    have H := staircase_four_signed_spectrum r a
    have E : ν.rowLens ∉ exteriorExceptionsTen := by
      rcases hh with e|e|e <;> rw [e] <;> decide
    simpa only [ite_eq_right E] using H) (fun a r ha hh => by
      rcases hh with e|e
      · obtain ⟨hp,hm⟩ := rectangle_twelve_three_signed a r ha e; omega
      · obtain ⟨hp,hm⟩ := rectangle_twelve_four_signed a r ha e; omega)
  obtain ⟨hp,hm⟩ := Shape.large_three_four_of_seeds H n hn t hr (by omega)
  exact ⟨hp,fun _ => Or.inl (by omega),fun _ => hm⟩
#print axioms all_large_four_row_boundary
end KiwiLean.S0047
