import KiwiLean.S0047.FinitePref11Data
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def pref11_5 : List (List ℕ) := [[2,2,2,2,2,1]]
theorem pref11_5_source : pref11_5.all srcCheck11 = true := by decide
theorem pref11_5_target : pref11_5.all rowCheck11 = true := by decide
end
end KiwiLean.S0047
