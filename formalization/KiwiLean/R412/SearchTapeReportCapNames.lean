import KiwiLean.R412.SearchTapePhysicalRateNames
import KiwiLean.R412.SearchTapeReportNumbers
import KiwiLean.R412.SearchTapeOldLookup
import KiwiLean.R412.ClockMemoryBits

set_option autoImplicit false
set_option synthInstance.maxSize 6144
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter BoardMeter
variable {h k:ℕ} (a:PriceCase h k)
def railBox:QueryCap:=⟨allAxesCap h a.n+2,axisRawFee h a.n a.d⟩
def scalarBox:QueryCap:=⟨a.scalarBudget,a.scalarBudget⟩
def rightCash:=axisCountFee h a.n a.d+axisSiteFee h a.n a.d+3
def addressCash:=a.equalityCash+(2*(1+shelfAxes h*(a.d+4)+3)+(2*shelfAxes h+2)+4)
def terminalDirs (M s:ℕ):=dirCap a.railBox a.scalarBox (a.probeBox M s) a.rightCash
def terminalJoint (N M s:ℕ) (old:QueryCap):=jointCap N a.d (Shape.boardShelf h) a.boardTableCash
  (a.terminalDirs M s) a.scalarBox old
def oldBox (nv ln N M s:ℕ):QueryCap:=
  let r:=a.cartRate N M s
  ⟨Kit.metricBits nv M N a.w.numCols ln (r+s+1)+1,oldLookup nv r⟩

end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
