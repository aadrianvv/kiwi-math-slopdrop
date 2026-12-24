import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows06 : List (List ℕ) := [[5,4,1,1,1],[5,4,2,1],[5,4,3],[5,5,1,1],[5,5,2],[6,1,1,1,1,1,1],[6,2,1,1,1,1]]
theorem sum06 : (rows06.map term).sum = (-73624320 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
