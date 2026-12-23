import KiwiLean.R412.SearchTapeCodeCircuit
import KiwiLean.R412.SearchTapeExpectedReceipt
import KiwiLean.R412.SearchMetadataClockBinding
import KiwiLean.R412.SearchMetadataProofApplication
/-! Composition at one *actual* emitted row, on one flat Boolean input.
No LP point, trajectory, random-vs-global success assertion or price
inequality is a premise. The sole terminal boundary is the native
physical publisher on the stored report for the same trajectory. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p scr M
local notation "dev" => a.publishedReport p scr
local notation "pack" => (C).namedBox (a.resultVertices p scr) (a.resultPieces p)
local notation "viewDisk" => fun z:DiskFrame×Fraction=>(z.1.interpret a.n,z.2.read)

local notation "rowSys" => a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
local notation "visits" => (a.w.listing a.z.2.key.standardPrint List.mem_finRange).visit
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o
  (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
local notation "MN" => a.w.renderMenu scr
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt

attribute [local irreducible] Fintype.card codeSheet Snapshot.ordinals cutBound outer

-- Pin the graph and alphabet before specialized proof application.
set_option maxHeartbeats 100000 in
set_option linter.defProp false in
def originModel (bits:Word) :=
  let _v:=a.resultVertices p scr
  let _e:=a.resultPieces p
  let _g:Adj (Fin a.n):=ForestMeter.flatAdj bits
  let _c:=(cart);let _d:=(dev)
  let _atC:=code_circuit_setup (U:=(verifierBooks p).gaps.Id) (Z:=((books).xs.Id⊕(verifierBooks p).fresh.Id)) (n:=a.n) (H:=H) C
  metadataApp% _atC [_v,_e,_g,_c,_d]
#print axioms originModel
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
