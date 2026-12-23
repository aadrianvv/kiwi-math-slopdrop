import KiwiLean.R412.SearchMetadataPageDims
import KiwiLean.R412.SearchMetadataFaceColumnTransfer
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "R" => a.z.2.key.rowSteps (edgeVal (rowEdge a.rows)) (clues a.o a.z.2) a.z.1.val a.w.tag
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "T" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
theorem published_column (j:Fin (N+1)) (e:a.z.2.key.Cells)
    (q:RulerIndex (a.z.2.key.Points (X:=Fin a.n)) a.w.Label (R e)):
    (((a.publishedFace p scr).face j e).col q).1=
      (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column (.inr (j,⟨e,q⟩)) := by
  let Z:=a.pageDims p scr;let K:=a.pageKeys p scr
  let l:a.w.Column:=.inr (j,⟨e,q⟩)
  apply Fin.ext
  exact ((S).faceColCast K a.o Z.1 Z.2.1 Z.2.2 j e q).trans
    (sem_column a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits l)
#print axioms published_column
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
