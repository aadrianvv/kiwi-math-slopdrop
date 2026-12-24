import KiwiLean.S0047.StaircaseSplitAssembly
import KiwiLean.S0047.BaseCoverAllRegular
import KiwiLean.S0047.CriticalHookLRFinish

/-! The statement concerns the genuine exchange-eigenspaces in every
ordinary staircase square from index eight. No finite-base, character
or branching obligations are parameters of the endpoint. -/
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

theorem staircase_complete {m : ℕ} (hm : 8 ≤ m) :
    OptimalSplitSource (stairTableau m) := by
  apply staircase_optimal_of_regular_and_hook hm (BaseCert.all_regular_staircases m hm)
  intro p
  cases p with
  | false => exact (CriticalHook.critical_hook_both hm).2
  | true => exact (CriticalHook.critical_hook_both hm).1

#print axioms staircase_complete
end
end KiwiLean.S0047
