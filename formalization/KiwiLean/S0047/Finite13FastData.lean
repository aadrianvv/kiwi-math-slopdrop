import KiwiLean.S0047.FinitePref13Data
import KiwiLean.S0047.SmallHookLift
import KiwiLean.S0047.FiniteClassListEnergy
namespace KiwiLean.S0047.Thirteen
noncomputable section
def sourceCheck (v:List ℕ):Bool:=decide (prefixX13 (rowCutType v)=fastSmallChar 3 srcRows13 (quickFullRows 13 (rowCutType v)))
def targetCheck:=prefixPairCheck 13 (fastSmallChar 3) prefixX13 prefixU13 prefixOrder13 prefixLimit13
end
end KiwiLean.S0047.Thirteen
