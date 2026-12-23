import KiwiLean.R412.SearchStaticPageInventory
import KiwiLean.R412.SearchStaticFieldStream
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u v
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
variable (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n) (con:(sourceGraph n bits L).Connected)
theorem printFields_original :
    let o:=firstVertex n hn
    (printFields H put bits L len hn con).1.map (fun p=>(inputOf o p.1,p.2.isSome))=
      (pages ((Executable.stock h).serial o (List.finRange n))).map (fun i=>(i,
        (program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i).isSome)) := by
  let o:=firstVertex n hn;let a:=inputStock h n bits L len hn con
  let read:=fun v:FieldPage Ω n=>(inputOf o v.1,v.2.isSome)
  let meaning:=fun i:Input h (Fin n)=>(i,(program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i).isSome)
  let leaf:=fun (c:CacheCell h n)=>c.1.2.key.scripts.map (fun s=>meaning ⟨serialMean o c.1,s⟩)
  have obs:=observeFields a.deck (fieldScripts H put a con hn) read leaf (fieldScripts_order H put a con hn)
  calc _ = a.deck.flatMap leaf := obs
       _ = (pages (a.deck.map (fun c=>serialMean o c.1))).map meaning := orderedPages a.deck o meaning
       _ = _ := congrArg (fun names=>(pages names).map meaning) a.order
#print axioms printFields_original
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
