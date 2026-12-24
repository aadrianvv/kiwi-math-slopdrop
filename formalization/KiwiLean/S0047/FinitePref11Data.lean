import KiwiLean.S0047.FinitePrefixShell
import KiwiLean.S0047.SmallHookLift
import KiwiLean.S0047.SpectralHint
import KiwiLean.S0047.FiniteSources
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def srcRows11 : List ℕ := [4,3,3,1]
def prefixOrder11 : List (Multiset ℕ) := ([[],[2,2,2,2],[3],[2,2,2,2,2],[2,2,2],[2,2],[5],[3,2,2,2],[3,2,2],[3,2,2,2,2],[4,2],[5,2,2],[4,4,2],[4,4],[2],[3,2],[5,2,2,2],[5,2],[4,3,2],[8,2],[4,2,2,2],[4,2,2],[4,4,3],[5,4,2],[10],[5,5],[4,3,2,2],[7,2,2],[8],[8,3],[7,4],[7,2],[4,3],[7],[5,4],[7,3],[4],[11],[9,2],[9],[6,5],[6,4],[6,3,2],[6,3],[6,2,2],[6,2],[6],[5,3,3],[5,3,2],[5,3],[4,3,3],[3,3,3,2],[3,3,3],[3,3,2,2],[3,3,2],[3,3]] : List (List ℕ)).map (fun v => (v : Multiset ℕ))
def prefixX11 (u : Multiset ℕ) : ℤ := hintValue #[(0,1188),(2,0),(4,-90),(8,0),(10,12),(16,18),(20,0),(32,0),(36,0),(40,-8),(42,0),(64,-2),(72,0),(80,0),(84,6),(128,0),(136,4),(144,0),(160,0),(164,0),(168,0),(170,-12),(256,0),(272,0),(288,0),(292,0),(320,0),(328,-2),(336,2),(340,0),(512,0),(528,-2),(544,0),(576,1),(584,0),(640,0),(648,0),(656,0),(672,0),(676,0),(680,0),(682,0),(1024,0),(1056,0),(1088,0),(1152,0),(1160,-2),(1168,0),(1280,0),(1296,2),(1312,0),(1316,0),(1344,-2),(1352,0),(1360,0),(1364,6)] (insertionDesc u)
def prefixU11 (p : Bool) : ℤ := if p then 2077270272000 else 2059866547200
def prefixLimit11 (v : List ℕ) : ℕ := (hintValue #[(1056,20),(1088,20),(1152,18),(1160,7),(1168,5),(1296,3),(1312,3),(1316,7),(1344,8),(1352,1),(1360,4),(1364,10),(1552,6),(1568,4),(1600,4),(1608,2),(1664,6),(1672,1),(1680,1),(1696,3),(1700,3),(1704,2),(1706,14),(1792,18),(1808,2),(1824,2),(1828,5),(1856,4),(1864,1),(1872,1),(1876,4),(1920,23),(1928,4),(1936,1),(1952,3),(1956,3),(1960,2),(1962,9),(1984,7),(1992,3),(2000,3),(2004,4),(2016,9),(2020,5),(2024,4),(2026,10),(2032,7),(2036,6),(2040,12),(2042,12),(2044,19),(2046,22)] v).toNat

theorem finiteSource11_rows : (finiteSource 1).rowLens = srcRows11 := by
  change (ofRowLens (finiteSourceRows 1) _).rowLens = srcRows11
  rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 1, 0 < x)]
  rfl

theorem orderValid11 : ∀ u ∈ prefixOrder11, u ∈ quickClassCatalogue 11 := by decide
theorem energyValid11 (p : Bool) : energy (quickClassCatalogue 11) (classSize 11) (twiceSignedRow p prefixX11) = prefixU11 p := by cases p <;> decide

def rowCheck11 := prefixPairCheck 11 (fastSmallChar 1) prefixX11 prefixU11 prefixOrder11 prefixLimit11
def srcCheck11 (v : List ℕ) : Bool :=
  let u := rowCutType v
  decide (prefixX11 u = (fastSmallChar 1) srcRows11 (quickFullRows 11 u))
end
end KiwiLean.S0047
