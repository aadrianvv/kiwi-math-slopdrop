import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows10 : List (List ℕ) := [[9,1,1,1],[9,2,1],[9,3],[10,1,1],[10,2],[11,1],[12]]
theorem sum10 : (rows10.map term).sum = (0 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
