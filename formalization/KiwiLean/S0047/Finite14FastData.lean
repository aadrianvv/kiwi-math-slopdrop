import KiwiLean.S0047.FinitePref14Data
import KiwiLean.S0047.CompactSmallChar
import KiwiLean.S0047.FiniteClassListEnergy
namespace KiwiLean.S0047.Fourteen
noncomputable section
def sourceCheck (v:List ℕ):Bool:=decide (prefixX14 (rowCutType v)=compactChar 4 srcRows14 (quickFullRows 14 (rowCutType v)))
def targetCheck:=prefixPairCheck 14 (compactChar 4) prefixX14 prefixU14 prefixOrder14 prefixLimit14
end
end KiwiLean.S0047.Fourteen
