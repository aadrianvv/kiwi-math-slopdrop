import KiwiLean.S0047.RectTwelveClassSplit
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def rows09 : List (List ℕ) := [[7,4,1],[7,5],[8,1,1,1,1],[8,2,1,1],[8,2,2],[8,3,1],[8,4]]
theorem sum09 : (rows09.map term).sum = (0 : ℤ) := by decide
end
end KiwiLean.S0047.Rect12Cert
