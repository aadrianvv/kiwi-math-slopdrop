import KiwiLean.S0047.ActualTenSpectrum
import KiwiLean.S0047.StaircaseFourData
namespace KiwiLean.S0047
open OAI.Saxl

theorem staircase_four_optimal : ∀ a : Tableau 10 (staircase 4), OptimalSplitSource a := by
  rw [staircase_four_eq_finiteSource]; exact degree_ten_optimal_split_square

theorem staircase_four_signed_spectrum {μ : YoungDiagram} (t : Tableau 10 μ) :
    ∀ a : Tableau 10 (staircase 4),
    0 < signedMultiplicity a t true ∧
      if μ.rowLens ∈ exteriorExceptionsTen then signedMultiplicity a t false = 0 else 0 < signedMultiplicity a t false := by
  rw [staircase_four_eq_finiteSource]; exact fun a => degree_ten_signed_spectrum a t
#print axioms staircase_four_optimal
#print axioms staircase_four_signed_spectrum
end KiwiLean.S0047
