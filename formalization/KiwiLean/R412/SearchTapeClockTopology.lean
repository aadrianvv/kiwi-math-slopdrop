import KiwiLean.R412.SearchTapeClockInputs
import KiwiLean.R412.RationalTables
/-! True original table topology of a stored cart; this property is independent of every optimization algorithm. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact
variable {X I E L:Type} {m M N:ℕ} {n:E→ℕ} [Fintype X] [DecidableEq X]
structure ClockCart.Topology (p:ClockCart X I m) (B:Tables X I L E N m n) (M:ℕ):Prop where
  rows:∀v:TapeRow m,v.ok→p.Reads v (B.kit M v.point)
  listed:p.xs=B.vertices

end KiwiLean.R412.BitWork
