import KiwiLean.R412.SearchStaticFieldStock
import KiwiLean.R412.SearchProgramPages
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u v
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
variable (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n) (con:(sourceGraph n bits L).Connected)
theorem orderedPages {T:Type v} (rows:List (CacheCell h n)) (o:Fin n) (read:Input h (Fin n)→T) :
    rows.flatMap (fun c=>c.1.2.key.scripts.map (fun s=>read ⟨serialMean o c.1,s⟩))=
      (pages (rows.map (fun c=>serialMean o c.1))).map read := by
  simp only [pages,List.map_flatMap,List.flatMap_map,List.map_map];rfl
#print axioms orderedPages
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
