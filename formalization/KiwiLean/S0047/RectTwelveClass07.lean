import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows07 : List (List ℕ) := [[6,2,2,1,1],[6,2,2,2],[6,3,1,1,1],[6,3,2,1],[6,3,3],[6,4,1,1],[6,4,2]]
theorem sum07 : (rows07.map term).sum = (217324800 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
