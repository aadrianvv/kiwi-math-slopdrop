import KiwiLean.S0047.FinitePref11Data
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def pref11_8 : List (List ℕ) := [[3,2,2,2,2],[3,3,1,1,1,1,1],[3,3,2,1,1,1],[3,3,2,2,1]]
theorem pref11_8_source : pref11_8.all srcCheck11 = true := by decide
theorem pref11_8_target : pref11_8.all rowCheck11 = true := by decide
end
end KiwiLean.S0047
