import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows00 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1],[2,2,2,2,1,1,1,1],[2,2,2,2,2,1,1],[2,2,2,2,2,2]]
theorem sum00 : (rows00.map term).sum = (486541440 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
