import KiwiLean.R412.SearchStaticSweepData
import KiwiLean.R412.SearchStaticEmitFields
import KiwiLean.R412.SearchMetadataPageNumeric
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem PriceCase.put_sweep_source (a:PriceCase h k) (s:a.z.2.key.Script) (host:HostPass H a.z.2.key)
    (width:ℕ) (eq:width=a.d) [Nonempty a.z.2.key.Cells] (p:Placement H a.z.2.key) (ep:placementBook H a.z.2.key=some p):
    (sourceScan (a.put H s host width eq).1).1=a.sweepSource := by
  let v:=(a.put H s host width eq).1
  obtain ⟨X,J⟩:=a.put_clock_inputs H s host width eq p ep
  have C:=(a.put_numeric H s host width eq p ep).1
  have O:=(a.put_reads H s host width eq p ep).2.2.1
  have edges:v.tile.edges.length=Fintype.card a.z.2.key.Cells:=by
    calc _ = (freezeTile H ⟨a.z.2.key,s⟩ p).edges.length := congrArg (fun t:HostTile H ⟨a.z.2.key,s⟩=>t.edges.length) O
         _ = _ := by simp only [freezeTile,Shape.standardWords,Finset.length_toList,Finset.card_univ]
  rw [sourceScan_fields]
  change SweepSource.mk v.img.points.length v.tile.edges.length v.img.col.length v.head.j v.head.N v.head.l v.head.w v.head.bits=_
  rw [show v.img.points.length=a.m from X,edges,show v.img.col.length=a.w.numCols from C,show v.head=a.preflightHead.1 from J]
  rfl
#print axioms PriceCase.put_sweep_source
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
