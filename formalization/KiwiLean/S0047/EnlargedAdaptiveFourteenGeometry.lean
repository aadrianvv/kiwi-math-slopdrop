import KiwiLean.S0047.EnlargedAdaptiveExactCorner
/-! An actual obstruction to the ordinary five-column capacity at
index fourteen contains a six-by-eleven rectangle and four further
columns of height eight. The area identities use only the two first
rows and the five first columns, not a diagram search. -/
namespace KiwiLean.S0047.Marked
open OAI.Saxl
theorem fourteen_corner_dimensions (μ:YoungDiagram) {r:ℕ} (R:r≤23)
    (n:μ.card=105+2*r) (row:rowPrefix μ 2≤26)
    (cols:rowPrefix μ.transpose 5≤2*r+23):
    11≤μ.colLen 5 ∧ 8≤μ.colLen 9:=by
  have E:=corner_equality μ 5
  have G:=row_growth (by decide:0<2) row (μ.colLen 5)
  change rowPrefix μ (μ.colLen 5)≤26+(μ.colLen 5-2)*13 at G
  have H:=row_growth (μ:=μ.transpose) (by decide:0<5) cols 9
  change rowPrefix μ.transpose 9≤(2*r+23)+4*((2*r+23)/5) at H
  have B:(2*r+23)/5≤13:=by omega
  have E':=corner_equality μ 9
  have G':=row_growth (by decide:0<2) row (μ.colLen 9)
  change rowPrefix μ (μ.colLen 9)≤26+(μ.colLen 9-2)*13 at G'
  constructor <;> omega
#print axioms fourteen_corner_dimensions
end KiwiLean.S0047.Marked
