import KiwiLean.S0047.FinitePref12Data
import KiwiLean.S0047.SmallHookLift
import KiwiLean.S0047.FiniteClassListEnergy
namespace KiwiLean.S0047.Twelve
noncomputable section
def sourceCheck (v:List ℕ):Bool:=decide (prefixX12 (rowCutType v)=fastSmallChar 2 srcRows12 (quickFullRows 12 (rowCutType v)))
def targetCheck:=prefixPairCheck 12 (fastSmallChar 2) prefixX12 prefixU12 prefixOrder12 prefixLimit12
end
end KiwiLean.S0047.Twelve
