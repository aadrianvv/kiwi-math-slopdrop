import KiwiLean.R412.SearchMetadataPageWriter
import KiwiLean.R412.SearchMetadataHeaderBinding
import KiwiLean.R412.SearchMetadataSnapshotValues
/-! Bind an actual metered width input and erase the dependent source
witnesses from the emitted record. The final package contains no input
graph `G`, truth oracle, or successful embedding. Its two underlying
finite key *types* only track static Lean indexing of stored names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
namespace PriceCase
variable (a:PriceCase h k) (scr:a.z.2.key.Script)
variable (host:(∃p,placementBook H a.z.2.key=some p) ∧ Nonempty a.z.2.key.Cells)
    (width:ℕ) (eq:width=a.d)
theorem put_numeric [Nonempty a.z.2.key.Cells] (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p):
    let v:=(a.put H scr host width eq).1
    v.img.col.length=a.w.numCols ∧ v.head.bits=(a.w.toCode p scr a.o List.mem_finRange).bits := by
  let t:=freezeTile H (⟨a.z.2.key,scr⟩:ShelfKey h) p
  let r:=a.withTile H scr t
  have B:(a.payloadAtWidth H scr width eq).1=some r.1:=by
    rw [a.payloadAtWidth_eq H scr width eq]
    simp only [payloadFor,fetchTile_at H (⟨a.z.2.key,scr⟩:ShelfKey h) p hp];rfl
  have J:(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr host width eq)=r.1:=by simp [B]
  change ((a.payloadAtWidth H scr width eq).1.get _).img.col.length=_ ∧
    ((a.payloadAtWidth H scr width eq).1.get _).head.bits=_
  rw [J]
  have C:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  exact ⟨(congrArg List.length C.2.1).trans (a.w.metadataAlphabet_spec a.z.2.key.standardPrint List.mem_finRange).1,
    (a.preflightHead_actual p scr).2.2.2.2⟩
#print axioms put_numeric
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
