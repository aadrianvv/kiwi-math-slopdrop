import KiwiLean.R412.SearchTapeLayerSquare
import KiwiLean.R412.SearchTapeLayerGate
import KiwiLean.R412.SearchTapeBatchBudget

/-! The literal transition of the dynamic graph-only word program.
All prospective states retain one split and one normalized distance
table; rejected and failed partitions have the original distinct exits. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact PrivateGrid
variable {X I:Type} {M t N m:ℕ}

structure LiveStep (X I:Type) (M t:ℕ) where
  xs:List X
  names:List I
  eq:X→X→Bool×ℕ
  tag:Fin M×X→Fin M×X→Bool×ℕ
  item:Option (Cell X M)→Option (Cell X M)→Bool×ℕ
  mass:I→Fraction×ℕ
  support:I→X→Bool×ℕ
  blocked:X→Bool×ℕ
  path:Cell X M→X→X→Fraction×ℕ
  profile:X→X→Fraction×ℕ
  width:Fraction×ℕ
  small:Fraction×ℕ
  theta:Fraction×ℕ
  cap:Fraction×ℕ
  scale:Fraction×ℕ
  bySlot:Option (Cell X M)→Fraction×ℕ
  colours:Option (Cell X M)→Fin t→Fin M→X→Word×ℕ
  fresh:Fin t→Fin M→X→Word×ℕ

def LiveStep.cells (L:LiveStep X I M t):=List.finRange M ×ˢ L.xs
def LiveStep.pages (L:LiveStep X I M t):=none::L.cells.map some
def LiveStep.byMetric (L:LiveStep X I M t) : Option (Cell X M)→X→X→Fraction×ℕ
  | none=>L.profile
  | some i=>L.path i

def LiveStep.bump (L:LiveStep X I M t) (s:TapeStage X M) (h:ℕ)
    (col:List (Option (Cell X M)×SplitRows X M)) (i:Slot X (Cell X M) M) (x:X) :=
  let p:=physicalPatch s L.eq L.tag L.item h col L.blocked L.path L.profile i
  p.valueWord L.mass L.support L.xs s.tree.root L.names L.theta.1 L.cap.1 L.scale.1 i.2.2.2.2 x

def LiveStep.freshTable (L:LiveStep X I M t) (s:TapeStage X M) (h:ℕ)
    (col:List (Option (Cell X M)×SplitRows X M)) :=
  metricPage L.xs (layerWord L.xs L.cells (pageRead L.eq s.costs) L.profile (L.bump s h col))

def LiveStep.complete (L:LiveStep X I M t) (hm:0<M) (s:TapeStage X M) (h:ℕ)
    (col:List (Option (Cell X M)×SplitRows X M)) : Guarded (TapeStage X M)×ℕ :=
  let row:=L.freshTable s h col
  let d:=pageRead L.eq row.1
  let valid:=metricWords L.xs d
  if valid.1 then
    let a:=firstBatch hm L.xs s.tree.root L.eq L.tag L.small.1 L.fresh d
    (a.1.map (fun v=>some ⟨s.tree.push h v,row.1⟩),
      L.theta.2+L.cap.2+L.scale.2+row.2+valid.2+L.small.2+a.2+8)
  else (some none,L.theta.2+L.cap.2+L.scale.2+row.2+valid.2+6)

def LiveStep.execute (L:LiveStep X I M t) (hm:0<M) (s:TapeStage X M) (h:ℕ) : Guarded (TapeStage X M)×ℕ :=
  let valid:=allowLayer L.xs L.cells L.width L.small (pageRead L.eq s.costs) L.profile L.path
  if valid.1 then
    let a:=colourPages hm L.xs s.tree.root L.eq L.tag L.pages L.bySlot L.colours L.byMetric
    match a.1 with
    | none=>(none,valid.2+a.2+4)
    | some col=>let v:=L.complete hm s h col;(v.1,valid.2+a.2+v.2+4)
  else (some none,valid.2+3)

theorem LiveStep.cells_cover (L:LiveStep X I M t) (A:∀x,x∈L.xs) (p:Cell X M) : p∈L.cells :=
  List.mem_product.mpr ⟨List.mem_finRange _,A _⟩
theorem LiveStep.pages_cover (L:LiveStep X I M t) (A:∀x,x∈L.xs) (p:Option (Cell X M)) : p∈L.pages := by
  cases p with
  | none=>exact List.mem_cons_self
  | some c=>exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,L.cells_cover A c,rfl⟩)

#print axioms LiveStep.cells_cover
end KiwiLean.R412.BitWork
