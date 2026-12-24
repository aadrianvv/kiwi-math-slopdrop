import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows08 : List (List ℕ) := [[6,5,1],[6,6],[7,1,1,1,1,1],[7,2,1,1,1],[7,2,2,1],[7,3,1,1],[7,3,2]]
theorem sum08 : (rows08.map term).sum = (127733760 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
