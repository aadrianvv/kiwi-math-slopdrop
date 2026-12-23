import KiwiLean.R412.SearchStaticSolverInput
import KiwiLean.R412.SearchStaticObservedFlags
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
variable {bits:List Bool} {L:SourceLaws n bits}
theorem bareCode_original (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) :
    let o:=firstVertex n hn
    (bareCode H h n bits L len hn con).1.map (fun p=>(inputOf o p.1,p.2.map (fun v=>wordsRead v.2)))=
      (pages ((Executable.stock h).serial o (List.finRange n))).map (fun i=>(i,(program (H₀:=H) (flatAdj bits) o
        (List.finRange n) List.mem_finRange i).map Code.rationalRows)) := by
  let o:=firstVertex n hn;let xs:=(bareCode H h n bits L len hn con).1
  let names:=pages ((Executable.stock h).serial o (List.finRange n))
  let name:=fun p:FieldPage (JointField H h) n=>inputOf o p.1
  let flag:=fun p:FieldPage (JointField H h) n=>p.2.isSome
  let read:=fun p:FieldPage (JointField H h) n=>p.2.map (fun u=>wordsRead u.2)
  let run:=fun i:Input h (Fin n)=>program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i
  have flags:=printFields_original H (jointWriter (h:=h) H) bits L len hn con
  refine orderedObservations xs names name flag read run Code.rationalRows flags ?_
  intro p hp
  exact witnessedRead p.2 (run (name p)) (fun v=>wordsRead v.2) Code.rationalRows
    (fun v ev=>bareCode_lp_input bits L len hn con p hp v.1 v.2 ev)
#print axioms bareCode_original
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
