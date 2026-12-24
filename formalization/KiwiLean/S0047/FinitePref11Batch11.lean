import KiwiLean.S0047.FinitePref11Data
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def pref11_11 : List (List ℕ) := [[4,2,2,2,1],[4,3,1,1,1,1],[4,3,2,1,1],[4,3,2,2],[4,3,3,1],[4,4,1,1,1],[4,4,2,1],[4,4,3]]
theorem pref11_11_source : pref11_11.all srcCheck11 = true := by decide
theorem pref11_11_target : pref11_11.all rowCheck11 = true := by decide
end
end KiwiLean.S0047
