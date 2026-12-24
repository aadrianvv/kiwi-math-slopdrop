import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows01 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1],[3,2,2,1,1,1,1,1],[3,2,2,2,1,1,1],[3,2,2,2,2,1],[3,3,1,1,1,1,1,1],[3,3,2,1,1,1,1]]
theorem sum01 : (rows01.map term).sum = (-6652800 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
