import KiwiLean.S0047.FinitePref11Data
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def pref11_3 : List (List ℕ) := [[2,2,2,1,1,1,1,1]]
theorem pref11_3_source : pref11_3.all srcCheck11 = true := by decide
theorem pref11_3_target : pref11_3.all rowCheck11 = true := by decide
end
end KiwiLean.S0047
