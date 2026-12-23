import KiwiLean.R412.SearchStaticFieldStream
/-! Trace every positive output all the way to its actual preparation,
raw colour/forest sources, complete runs and typed callback. The property
can concern the original geometric Code, not merely a header or tag. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
attribute [local irreducible] inputStock fieldFlat fieldScripts fieldMap
variable (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n) (con:(sourceGraph n bits L).Connected)
theorem allFields_cells : let a:=inputStock h n bits L len hn con
    (printFields H put bits L len hn con).1=a.deck.attach.flatMap (fun c=>(fieldScripts H put a con hn c).1) :=
  fieldFlat_val (fieldScripts H put (inputStock h n bits L len hn con) con hn) (inputStock h n bits L len hn con).deck.attach
variable {bits L} {o:Fin n} (a:InputStock h n bits L o) (c:{u//u∈a.deck})
theorem scripted_cells : (fieldScripts H put a con hn c).1=(stampRecords 0 c.val.1.2.key.scripts).1.map (fun v=>(fieldOne H put a con hn c v).1) := by
  unfold fieldScripts;exact fieldMap_val _ _
#print axioms allFields_cells
#print axioms scripted_cells
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
