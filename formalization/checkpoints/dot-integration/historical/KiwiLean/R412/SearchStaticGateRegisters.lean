import KiwiLean.R412.SearchStaticPhysicalCapacity
import KiwiLean.R412.SearchStaticSweepInputs
import KiwiLean.R412.SearchStaticRegisterQuotes
import KiwiLean.R412.SearchStaticHeaderRead
import KiwiLean.R412.SearchStaticMeasuredSolver
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem bareCode_gate_registers (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1) (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine)
    (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      (readGateRegisters imageV).1=(C.m,C.bits) ∧ wordsRead raw=C.rationalRows := by
  obtain ⟨C,V,m,b,T⟩:=bareCode_solver_dimensions bits L len hn con p hp imageV raw hv
  refine ⟨C,V,?_,T⟩
  rw [readGateRegisters_exact,m,b]
#print axioms bareCode_gate_registers
#print axioms bareCode_gate_register_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

