import KiwiLean.S0047.FinitePiece39Reduction
import KiwiLean.S0047.FinitePiece39Block2
import KiwiLean.S0047.FinitePiece39Block5
import KiwiLean.S0047.FinitePiece39Block6
import KiwiLean.S0047.FinitePiece39Block7
import KiwiLean.S0047.FinitePiece39Block8
import KiwiLean.S0047.FinitePiece39Block9
import KiwiLean.S0047.FinitePiece39Block10
import KiwiLean.S0047.FinitePiece39Block11
import KiwiLean.S0047.FinitePiece39Block12
import KiwiLean.S0047.FinitePiece39Block13
import KiwiLean.S0047.FinitePiece39Block15

namespace KiwiLean.S0047.FiniteCore.ThirtyNine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem covered : Covered := by
  intro x y lo hi le pos gap
  rcases (by omega : x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 ∨ x=19 ∨ x=20 ∨ x=21) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=1 ∨ y=2) with rfl|rfl
    · exact ⟨_,band_ok201⟩
    · exact ⟨_,band_ok202⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3) with rfl|rfl|rfl
    · exact ⟨_,band_ok301⟩
    · exact ⟨_,band_ok302⟩
    · exact ⟨_,band_ok303⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok401⟩
    · exact ⟨_,band_ok402⟩
    · exact ⟨_,band_ok403⟩
    · exact ⟨_,band_ok404⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok501⟩
    · exact ⟨_,band_ok502⟩
    · exact ⟨_,band_ok503⟩
    · exact ⟨_,band_ok504⟩
    · exact ⟨_,band_ok505⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok601⟩
    · exact ⟨_,band_ok602⟩
    · exact ⟨_,band_ok603⟩
    · exact ⟨_,band_ok604⟩
    · exact ⟨_,band_ok605⟩
    · exact ⟨_,band_ok606⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok701⟩
    · exact ⟨_,band_ok702⟩
    · exact ⟨_,band_ok703⟩
    · exact ⟨_,band_ok704⟩
    · exact ⟨_,band_ok705⟩
    · exact ⟨_,band_ok706⟩
    · exact ⟨_,band_ok707⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok801⟩
    · exact ⟨_,band_ok802⟩
    · exact ⟨_,band_ok803⟩
    · exact ⟨_,band_ok804⟩
    · exact ⟨_,band_ok805⟩
    · exact ⟨_,band_ok806⟩
    · exact ⟨_,band_ok807⟩
    · exact ⟨_,band_ok808⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok901⟩
    · exact ⟨_,band_ok902⟩
    · exact ⟨_,band_ok903⟩
    · exact ⟨_,band_ok904⟩
    · exact ⟨_,band_ok905⟩
    · exact ⟨_,band_ok906⟩
    · exact ⟨_,band_ok907⟩
    · exact ⟨_,band_ok908⟩
    · exact ⟨_,band_ok909⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1001⟩
    · exact ⟨_,band_ok1002⟩
    · exact ⟨_,band_ok1003⟩
    · exact ⟨_,band_ok1004⟩
    · exact ⟨_,band_ok1005⟩
    · exact ⟨_,band_ok1006⟩
    · exact ⟨_,band_ok1007⟩
    · exact ⟨_,band_ok1008⟩
    · exact ⟨_,band_ok1009⟩
    · exact ⟨_,band_ok1010⟩
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1103⟩
    · exact ⟨_,band_ok1104⟩
    · exact ⟨_,band_ok1105⟩
    · exact ⟨_,band_ok1106⟩
    · exact ⟨_,band_ok1107⟩
    · exact ⟨_,band_ok1108⟩
    · exact ⟨_,band_ok1109⟩
    · exact ⟨_,band_ok1110⟩
    · exact ⟨_,band_ok1111⟩
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1204⟩
    · exact ⟨_,band_ok1205⟩
    · exact ⟨_,band_ok1206⟩
    · exact ⟨_,band_ok1207⟩
    · exact ⟨_,band_ok1208⟩
    · exact ⟨_,band_ok1209⟩
    · exact ⟨_,band_ok1210⟩
    · exact ⟨_,band_ok1211⟩
    · exact ⟨_,band_ok1212⟩
  · rcases (by omega : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1305⟩
    · exact ⟨_,band_ok1306⟩
    · exact ⟨_,band_ok1307⟩
    · exact ⟨_,band_ok1308⟩
    · exact ⟨_,band_ok1309⟩
    · exact ⟨_,band_ok1310⟩
    · exact ⟨_,band_ok1311⟩
    · exact ⟨_,band_ok1312⟩
    · exact ⟨_,band_ok1313⟩
  · rcases (by omega : y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1406⟩
    · exact ⟨_,band_ok1407⟩
    · exact ⟨_,band_ok1408⟩
    · exact ⟨_,band_ok1409⟩
    · exact ⟨_,band_ok1410⟩
    · exact ⟨_,band_ok1411⟩
    · exact ⟨_,band_ok1412⟩
    · exact ⟨_,band_ok1413⟩
    · exact ⟨_,band_ok1414⟩
  · rcases (by omega : y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1507⟩
    · exact ⟨_,band_ok1508⟩
    · exact ⟨_,band_ok1509⟩
    · exact ⟨_,band_ok1510⟩
    · exact ⟨_,band_ok1511⟩
    · exact ⟨_,band_ok1512⟩
    · exact ⟨_,band_ok1513⟩
    · exact ⟨_,band_ok1514⟩
    · exact ⟨_,band_ok1515⟩
  · rcases (by omega : y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1608⟩
    · exact ⟨_,band_ok1609⟩
    · exact ⟨_,band_ok1610⟩
    · exact ⟨_,band_ok1611⟩
    · exact ⟨_,band_ok1612⟩
    · exact ⟨_,band_ok1613⟩
    · exact ⟨_,band_ok1614⟩
    · exact ⟨_,band_ok1615⟩
    · exact ⟨_,band_ok1616⟩
  · rcases (by omega : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1709⟩
    · exact ⟨_,band_ok1710⟩
    · exact ⟨_,band_ok1711⟩
    · exact ⟨_,band_ok1712⟩
    · exact ⟨_,band_ok1713⟩
    · exact ⟨_,band_ok1714⟩
    · exact ⟨_,band_ok1715⟩
    · exact ⟨_,band_ok1716⟩
    · exact ⟨_,band_ok1717⟩
  · rcases (by omega : y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1810⟩
    · exact ⟨_,band_ok1811⟩
    · exact ⟨_,band_ok1812⟩
    · exact ⟨_,band_ok1813⟩
    · exact ⟨_,band_ok1814⟩
    · exact ⟨_,band_ok1815⟩
    · exact ⟨_,band_ok1816⟩
    · exact ⟨_,band_ok1817⟩
    · exact ⟨_,band_ok1818⟩
  · rcases (by omega : y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 ∨ y=19) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1911⟩
    · exact ⟨_,band_ok1912⟩
    · exact ⟨_,band_ok1913⟩
    · exact ⟨_,band_ok1914⟩
    · exact ⟨_,band_ok1915⟩
    · exact ⟨_,band_ok1916⟩
    · exact ⟨_,band_ok1917⟩
    · exact ⟨_,band_ok1918⟩
    · exact ⟨_,band_ok1919⟩
  · rcases (by omega : y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 ∨ y=19 ∨ y=20) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok2012⟩
    · exact ⟨_,band_ok2013⟩
    · exact ⟨_,band_ok2014⟩
    · exact ⟨_,band_ok2015⟩
    · exact ⟨_,band_ok2016⟩
    · exact ⟨_,band_ok2017⟩
    · exact ⟨_,band_ok2018⟩
    · exact ⟨_,band_ok2019⟩
    · exact ⟨_,band_ok2020⟩
  · rcases (by omega : y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 ∨ y=19 ∨ y=20 ∨ y=21) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok2113⟩
    · exact ⟨_,band_ok2114⟩
    · exact ⟨_,band_ok2115⟩
    · exact ⟨_,band_ok2116⟩
    · exact ⟨_,band_ok2117⟩
    · exact ⟨_,band_ok2118⟩
    · exact ⟨_,band_ok2119⟩
    · exact ⟨_,band_ok2120⟩
    · exact ⟨_,band_ok2121⟩

#print axioms covered

end
end KiwiLean.S0047.FiniteCore.ThirtyNine
