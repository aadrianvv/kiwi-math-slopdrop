import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows04 : List (List ℕ) := [[4,3,3,2],[4,4,1,1,1,1],[4,4,2,1,1],[4,4,2,2],[4,4,3,1],[4,4,4],[5,1,1,1,1,1,1,1]]
theorem sum04 : (rows04.map term).sum = (-8515584 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
