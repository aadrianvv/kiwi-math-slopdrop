import KiwiLean.R412.SearchMetadataFacePort
import KiwiLean.R412.SearchMetadataNamedImage
import KiwiLean.R412.SearchMetadataRailHeads
import KiwiLean.R412.SearchMetadataImageCase
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "R" => a.z.2.key.rowSteps (edgeVal (rowEdge a.rows)) (clues a.o a.z.2) a.z.1.val a.w.tag
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt buildAxisRows savedCount
abbrev pageKeys:=snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
theorem pageDims : (S).degreeMax=N ∧ (S).col.length=a.w.numCols ∧ (S).rank=R := by
  have B:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  exact ⟨B.2.2,(congrArg List.length B.2.1).trans
    (a.w.metadataAlphabet_spec a.z.2.key.standardPrint List.mem_finRange).1,
    funext (savedCount_exact a.rows a.o a.z a.t a.base a.w a.colour a.d)⟩
def publishedFace :=
  let Z:=a.pageDims p scr;(S).faceAt (a.pageKeys p scr) a.o Z.1 Z.2.1 Z.2.2
theorem publishedFace_public :
    HEq (a.publishedFace p scr) ((S).facePage (a.pageKeys p scr) a.o) :=
  (S).faceAt_public (a.pageKeys p scr) a.o (a.pageDims p scr).1 (a.pageDims p scr).2.1 (a.pageDims p scr).2.2
#print axioms pageDims
#print axioms publishedFace_public
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
