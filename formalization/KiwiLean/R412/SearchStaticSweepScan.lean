import KiwiLean.R412.SearchMetadataPageMeta
import KiwiLean.R412.SearchMetadataWireCount
import KiwiLean.R412.SearchStaticCoinDimensions
/-! Read the actual dimensions from one physical page. Both counts of
source-dependent alphabets are obtained by walks; even the fixed-host
edge count is read from the tile on that page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n k:ℕ} {V E:Type} {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
def sourceScan (imageV:PageMeta H z s):SweepSource×ℕ:=
  let x:=wireLength imageV.img.points;let e:=wireLength imageV.tile.edges;let m:=wireLength imageV.img.col
  let j:=unaryAdd imageV.head.j 0;let N:=unaryAdd imageV.head.N 0;let l:=unaryAdd imageV.head.l 0
  let w:=unaryAdd imageV.head.w 0;let b:=unaryAdd imageV.head.bits 0
  (⟨x.1,e.1,m.1,j.1,N.1,l.1,w.1,b.1⟩,
    x.2*(x.1+2)+e.2*(e.1+2)+m.2*(m.1+2)+j.2+N.2+l.2+w.2+b.2+13)
def sourceScanFee (a:SweepSource):ℕ:=
  (3*a.vertices+1)*(a.vertices+2)+(3*a.edges+1)*(a.edges+2)+(3*a.cols+1)*(a.cols+2)+
    (2*a.depth+1)+(2*a.levels+1)+(2*a.paint+1)+(2*a.window+1)+(2*a.bitHeader+1)+13
theorem sourceScan_fields (imageV:PageMeta H z s): (sourceScan imageV).1=
    ⟨imageV.img.points.length,imageV.tile.edges.length,imageV.img.col.length,imageV.head.j,imageV.head.N,imageV.head.l,imageV.head.w,imageV.head.bits⟩ := by
  simp only [sourceScan,(wireLength_eq _).1,(unaryAdd_val ..).1,Nat.add_zero]
theorem sourceScan_toll (imageV:PageMeta H z s): (sourceScan imageV).2=sourceScanFee (sourceScan imageV).1 := by
  rw [sourceScan_fields]
  simp only [sourceScan,sourceScanFee,(wireLength_eq _).1,(wireLength_eq _).2,(unaryAdd_val ..).2]
theorem sourceScan_budget:VisitGrowth SweepSource.size sourceScanFee := by
  let x:=Growing.source SweepSource.size;let count:=(3*x+1)*(x+2);let tick:=2*x+1
  apply (count+count+count+tick+tick+tick+tick+tick+13).bound.mono
  intro a
  change sourceScanFee a≤(3*a.size+1)*(a.size+2)+(3*a.size+1)*(a.size+2)+(3*a.size+1)*(a.size+2)+
    (2*a.size+1)+(2*a.size+1)+(2*a.size+1)+(2*a.size+1)+(2*a.size+1)+13
  dsimp only [sourceScanFee];gcongr <;> dsimp only [SweepSource.size] <;> omega
def readSupplyRegisters (imageV:PageMeta H z s):(SweepSource×CoinRegisters)×ℕ:=
  let v:=sourceScan imageV;let c:=v.1.registers;((v.1,c.1),v.2+c.2+6)
def registerFee (a:SweepSource):ℕ:=sourceScanFee a+a.registers.2+6
theorem readSupply_fee (imageV:PageMeta H z s): (readSupplyRegisters imageV).2=registerFee (sourceScan imageV).1 :=
  congrArg (fun t=>t+(sourceScan imageV).1.registers.2+6) (sourceScan_toll imageV)
theorem registerFee_growth:VisitGrowth SweepSource.size registerFee :=
  (sourceScan_budget.add SweepSource.registers_budget).add (VisitGrowth.const 6)
def formalSweep {X:Type} (C:Code X H):SweepSource:=
  ⟨Fintype.card C.X,Fintype.card C.E,C.m,C.j,C.N,C.l,C.w,C.bits⟩
#print axioms sourceScan_budget
#print axioms registerFee_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
