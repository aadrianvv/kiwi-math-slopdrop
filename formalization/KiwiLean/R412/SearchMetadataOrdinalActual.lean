import KiwiLean.R412.SearchMetadataOrdinalLabels
import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchMetadataBucketInputs
import KiwiLean.R412.SearchMetadataRawFeed
import KiwiLean.R412.SearchMetadataImageAnchor
import KiwiLean.R412.SearchMetadataImageCase
/-! Close the ordinal assumptions for the actual source, row and
script. Every label, including an inactive one, has its own ordinal.
No equivalence of a graph-dependent type is an input to the checker. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter Bump.Exact Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
local notation "D" => ((S).ordinals K).1
variable [Nonempty a.z.2.key.Cells]
local notation "G" => a.w.toCode p scr a.o List.mem_finRange
theorem ordinal_bucket_reads (i:(D).ls.Id) (x:(D).xs.Id) (e:(D).es.Id):
    let menu:=FinBook.menu (D).xs (D).ls (D).es (G).chart
    let weights:=FinBook.weights (D).xs (D).ls (G).scales.labels
    ((S).ordinalAnchor K D i).1=menu.label i ∧
    (((S).ordinalActive K D i).1=true ↔ i∈weights.labels) ∧
    (((S).ordinalPoint K D i x).1=true ↔ x∈weights.points i) ∧
    (readMass (S).density).1.read=weights.mass i ∧
    ((S).ordinalRaw D e x).1.read=menu.raw e x := by
  let q:=(D).ls.equiv i;let y:=(D).xs.equiv x;let d:=(D).es.equiv e
  have B:=a.ordinal_bucket_core p scr i x
  have F:=savedFraction_exact a.rows a.o a.z a.t a.base a.w a.colour a.d d y
  have C:=a.w.rawFeed_eq p scr a.o List.mem_finRange d y
  exact ⟨B.1,B.2.1,B.2.2.1,B.2.2.2,(congrArg Fraction.read ((S).ordinal_raw D e x)).trans (F.trans C)⟩
#print axioms ordinal_bucket_reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
