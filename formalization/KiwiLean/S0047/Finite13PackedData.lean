import KiwiLean.S0047.FinitePref13Data
import KiwiLean.S0047.CompactSmallChar
import KiwiLean.S0047.FiniteClassListEnergy
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
def sourceCheck (v:List ℕ):Bool:=decide (prefixX13 (rowCutType v)=compactChar 3 srcRows13 (quickFullRows 13 (rowCutType v)))
def targetCheck:=prefixPairCheck 13 (compactChar 3) prefixX13 prefixU13 prefixOrder13 prefixLimit13
end
end KiwiLean.S0047.ThirteenPacked
