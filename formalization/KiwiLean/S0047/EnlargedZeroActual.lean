import KiwiLean.S0047.StaircaseComplete
import KiwiLean.S0047.EnlargedZeroSpecialization

/-! No change in source tableau is hidden here: the actual large-degree
witness used throughout the manuscript satisfies the whole split theorem
at every zero-radius (i.e. triangular) degree. -/
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

theorem large_zero_actual (n:ℕ) (hn:65≤n) (zero:armRadius n=0) : OptimalSplitSource (largeTableau n hn) :=
  rebase_optimal (largeDiagram_zero_radius n hn zero) (by omega) _
    (staircase_complete (Nat.le_trans (by decide : 8≤10) (parityIndex_ge_ten hn))) _

#print axioms large_zero_actual
end
end KiwiLean.S0047
