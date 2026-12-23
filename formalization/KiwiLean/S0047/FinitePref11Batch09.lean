import KiwiLean.S0047.FinitePref11Data
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def pref11_9 : List (List ℕ) := [[3,3,3,1,1],[3,3,3,2]]
theorem pref11_9_source : pref11_9.all srcCheck11 = true := by decide
theorem pref11_9_target : pref11_9.all rowCheck11 = true := by decide
end
end KiwiLean.S0047
