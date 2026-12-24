import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows03 : List (List ℕ) := [[4,2,2,1,1,1,1],[4,2,2,2,1,1],[4,2,2,2,2],[4,3,1,1,1,1,1],[4,3,2,1,1,1],[4,3,2,2,1],[4,3,3,1,1]]
theorem sum03 : (rows03.map term).sum = (52889760 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
