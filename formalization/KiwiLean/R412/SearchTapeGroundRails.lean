import KiwiLean.R412.SearchTapePhysicalRateNames
import KiwiLean.R412.SearchTapeStripSized
import KiwiLean.R412.SearchMetadataFaceCharges
import KiwiLean.R412.SearchMetadataRailFees

/-! No runtime knowledge of a prepared row is required: the quantitative
bounds below are proved for the actual saved strip/LP arrays at all
finitely addressed real, and also geometrically wrong, candidate pages. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k)
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "F" => (a.publishedFace p scr)
local notation "R" => a.z.2.key.rowSteps (edgeVal (rowEdge a.rows)) (clues a.o a.z.2) a.z.1.val a.w.tag
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "T" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
variable [Nonempty a.z.2.key.Cells]
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt buildAxisRows savedCount
omit [Nonempty a.z.2.key.Cells] in
theorem groundAxes (e:a.z.2.key.Cells):R e≤allAxesCap h a.n ∧ (savedCount (S).axes (S).width e).2≤axisCountFee h a.n a.d:=by
  have B:=savedFees a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d e (.inl a.o)
  have E:(savedCount (S).axes (S).width e).1=R e:=congrFun (a.pageDims p scr).2.2 e
  exact ⟨E.symm.le.trans B.2.2.1,B.2.2.2.1⟩
omit [Nonempty a.z.2.key.Cells] in
theorem groundFaceNames (e:a.z.2.key.Cells):((F).labels e).length≤a.p.labels.length:=by
  change (S).labels.active.length≤a.p.labels.length
  have names:(S).labels.active=a.p.labels:=(snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees).1.trans a.truePorts.labels.symm
  exact (congrArg List.length names).le
omit [Nonempty a.z.2.key.Cells] in
theorem groundFaceSource:(F).source.length=a.m:=
  (listing_size (S).points (a.pageKeys p scr).points.2 (a.pageKeys p scr).points.1).trans a.size_m.symm
#print axioms groundAxes
#print axioms groundFaceNames
#print axioms groundFaceSource
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
