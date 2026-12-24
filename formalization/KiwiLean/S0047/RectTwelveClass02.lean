import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows02 : List (List ℕ) := [[3,3,2,2,1,1],[3,3,2,2,2],[3,3,3,1,1,1],[3,3,3,2,1],[3,3,3,3],[4,1,1,1,1,1,1,1,1],[4,2,1,1,1,1,1,1]]
theorem sum02 : (rows02.map term).sum = (265557600 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
