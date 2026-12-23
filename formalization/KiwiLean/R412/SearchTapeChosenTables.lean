import KiwiLean.R412.SearchTapeClockTopology
import KiwiLean.R412.SearchRawDeck
/-! Read back the exact original table store and move a topology
certificate across any proof-only choice of finite instances. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Adaptive
namespace Diagram.Search.Shape.PreparedRow
open Markers Stretch.Cone.Run Stretch Spread
variable {X V E:Type} {h:ℕ} [Fintype X] [DecidableEq X] {H:Diagram V E} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ} (w:b.PreparedRow g xs c D)
theorem source_table_projection (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) :
    (w.toCode p s o hx).scales=w.rawTables b.standardWords (Route.candidates b.RawRays) o
      (w.listing b.standardPrint hx).column.toEmbedding:=rfl
#print axioms source_table_projection
end Diagram.Search.Shape.PreparedRow
end KiwiLean.R412.Routing
namespace KiwiLean.R412.BitWork
open Routing Bump Bump.Exact
variable {n:ℕ} {Y F:Type} {H:Diagram Y F} (C:Code (Fin n) H)
def SourceTopology (c:ClockCart C.X C.I C.m):Prop:=c.Topology C.scales (4096*C.j)
theorem from_source_topology (c:ClockCart C.X C.I C.m) (B:Tables C.X C.I C.L C.E C.N C.m C.n)
    (F₁:Fintype C.X) (D₁:DecidableEq C.X) (eq:C.scales=B)
    (has:@ClockCart.Topology C.X C.I C.E C.L C.m C.N C.n F₁ D₁ c B (4096*C.j)):
    SourceTopology C c:=by
  obtain rfl : F₁=C.xFin:=Subsingleton.elim _ _
  obtain rfl : D₁=C.xDec:=Subsingleton.elim _ _
  subst B
  exact has
#print axioms from_source_topology
end KiwiLean.R412.BitWork
