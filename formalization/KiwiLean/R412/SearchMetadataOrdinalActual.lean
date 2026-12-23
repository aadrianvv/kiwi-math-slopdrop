import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchMetadataBucketInputs
import KiwiLean.R412.SearchMetadataSnapshotBoard
import KiwiLean.R412.SearchMetadataSnapshotBudget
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
def ordinalBuildBudget:=((4*a.cache.labels.1.length+1)*(a.d+1)+3)+((4*shelfAxes h+1)*(a.d+1)+3)+4
theorem growOrdinalBuild : Grow (fun a:PriceCase h k=>a.ordinalBuildBudget) := by
  let l:Growing (fun a:PriceCase h k=>a.n):=⟨fun a=>a.cache.labels.1.length,growGround.2.1.mono fun _=>Nat.le_add_right ..⟩
  let d:Growing (fun a:PriceCase h k=>a.n):=⟨_,growD⟩
  exact (((4*l+1)*(d+1)+3)+(Growing.constant (4*shelfAxes h+1)*(d+1)+3)+4).bound
theorem ordinal_setup_fee : ((S).ordinals K).2≤a.ordinalBuildBudget := by
  have P:(S).labels.bits.length=a.cache.labels.1.length:=by
    change (wholeList _ a.cache.labels.1).1.length=_
    rw [wholeList_val,List.length_map]
  have E:(S).axes.length=a.z.2.key.standardWords.edges.length:=by
    change (wholeList _ a.z.2.key.standardWords.edges).1.length=_
    rw [wholeList_val,List.length_map]
  have U:a.z.2.key.standardWords.edges.length≤shelfAxes h:=
    Finset.le_sup (f:=fun b:Shape h=>b.standardWords.edges.length) (Finset.mem_univ _)
  rw [((S).ordinals_spec K).2.2.2,P,E]
  change ((4*a.cache.labels.1.length+1)*(a.d+1)+3)+((4*a.z.2.key.standardWords.edges.length+1)*(a.d+1)+3)+4≤_
  unfold ordinalBuildBudget;gcongr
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
  have L:=a.labelCells_for_buckets p scr
  have B:=snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees
  have H:=(S).ordinal_matrix K D i x
  have T:=FinBook.weights_reads (D).xs (D).ls (G).scales.labels i x
  have M:((S).keyAnchor K q).1=(G).chart.label q:=sem_anchor a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits q
  exact ⟨((S).ordinalAnchor_val K D i).trans (congrArg (D).xs.equiv.symm M),
    (congrArg (·=true) H.1).to_iff.trans ((B.2.1 q).trans (by
       change q∈(a.w.write a.z.2.key.standardWords a.o).labels↔_
       rw [←B.1];exact (L.2.1 q).trans T.1.symm)),
    (congrArg (·=true) H.2).to_iff.trans ((L.2.2.1 q y).trans T.2.2.symm),
    L.2.2.2.1 q,(congrArg Fraction.read ((S).ordinal_raw D e x)).trans
      (snapshot_rail a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits d y (Fin.last _)).1⟩
#print axioms ordinal_setup_fee
#print axioms ordinal_bucket_reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
