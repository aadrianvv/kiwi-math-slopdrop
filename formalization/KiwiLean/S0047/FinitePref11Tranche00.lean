import KiwiLean.S0047.FinitePref11Data
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def pref11_12 : List (List ℕ) := [[5,1,1,1,1,1,1],[5,2,1,1,1,1],[5,2,2,1,1],[5,2,2,2],[5,3,1,1,1],[5,3,2,1],[5,3,3],[5,4,1,1],[5,4,2]]
theorem pref11_12_source : pref11_12.all srcCheck11 = true := by decide
theorem pref11_12_target : pref11_12.all rowCheck11 = true := by decide
def pref11_13 : List (List ℕ) := [[5,5,1],[6,1,1,1,1,1],[6,2,1,1,1],[6,2,2,1],[6,3,1,1],[6,3,2],[6,4,1]]
theorem pref11_13_source : pref11_13.all srcCheck11 = true := by decide
theorem pref11_13_target : pref11_13.all rowCheck11 = true := by decide
def pref11_14 : List (List ℕ) := [[6,5],[7,1,1,1,1],[7,2,1,1],[7,2,2],[7,3,1]]
theorem pref11_14_source : pref11_14.all srcCheck11 = true := by decide
theorem pref11_14_target : pref11_14.all rowCheck11 = true := by decide
def pref11_15 : List (List ℕ) := [[7,4],[8,1,1,1]]
theorem pref11_15_source : pref11_15.all srcCheck11 = true := by decide
theorem pref11_15_target : pref11_15.all rowCheck11 = true := by decide
def pref11_16 : List (List ℕ) := [[8,2,1],[8,3],[9,1,1],[9,2],[10,1],[11]]
theorem pref11_16_source : pref11_16.all srcCheck11 = true := by decide
theorem pref11_16_target : pref11_16.all rowCheck11 = true := by decide
end
end KiwiLean.S0047
