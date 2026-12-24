import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows05 : List (List ℕ) := [[5,2,1,1,1,1,1],[5,2,2,1,1,1],[5,2,2,2,1],[5,3,1,1,1,1],[5,3,2,1,1],[5,3,2,2],[5,3,3,1]]
theorem sum05 : (rows05.map term).sum = (-103251456 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
