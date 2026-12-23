import KiwiLean.R412.SearchStaticSweepScan
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {h n:ℕ} {V E:Type} {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
def readGateRegisters (imageV:PageMeta H z s) :=
  let m:=wireLength imageV.img.col;let b:=unaryAdd imageV.head.bits 0
  ((m.1,b.1),m.2*(m.1+2)+b.2+5)
theorem readGateRegisters_exact (imageV:PageMeta H z s) :
    let m:=imageV.img.col.length;let b:=imageV.head.bits
    readGateRegisters imageV=((m,b),(3*m+1)*(m+2)+(2*b+1)+5) := by
  simp only [readGateRegisters,(wireLength_eq _).1,(wireLength_eq _).2,(unaryAdd_val ..).1,(unaryAdd_val ..).2,Nat.add_zero]
#print axioms readGateRegisters_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
