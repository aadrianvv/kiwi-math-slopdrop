import KiwiLean.R412.SearchBits
import KiwiLean.R412.SearchStaticWireParameters

set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive
variable {h k:ℕ} (a:PriceCase h k)
set_option quotPrecheck false
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
abbrev lpWidth (rows:ℕ):=solutionBits a.w.numCols rows a.w.rawWidth (cutBound N (Fintype.card X))+1

end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
