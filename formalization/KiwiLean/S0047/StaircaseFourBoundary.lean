import KiwiLean.S0047.ActualTenSpectrum
import KiwiLean.S0047.StaircaseFourData
namespace KiwiLean.S0047
open OAI.Saxl

theorem staircase_four_two_row_signed {μ : YoungDiagram} (t : Tableau 10 μ)
    (hr : μ.rowLens = [7,3] ∨ μ.rowLens = [5,5]) : ∀ a : Tableau 10 (staircase 4),
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  rw [staircase_four_eq_finiteSource]
  intro a
  have hn : μ.rowLens ∉ exteriorExceptionsTen := by
    rcases hr with h|h <;> rw [h] <;> decide
  simpa only [ite_eq_right hn] using degree_ten_signed_spectrum a t
#print axioms staircase_four_two_row_signed
end KiwiLean.S0047
