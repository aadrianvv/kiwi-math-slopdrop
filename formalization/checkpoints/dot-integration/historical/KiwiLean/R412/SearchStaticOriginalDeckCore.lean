import KiwiLean.R412.SearchStaticActualProgram
import KiwiLean.R412.SearchStaticInputStock
import KiwiLean.R412.SearchStaticPageInventory

/-! ## SearchStaticEmitDeck -/
section
/-! Stream each original script on each actually materialized forest row.
All original multiplicities and failed programs are visible in the output.
The complete signed-word arrays are allocated afresh on the emitting
branches, without a successful-instance promise. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
variable {h n:ℕ} {V E:Type}
abbrev MatrixPage (h n:ℕ) := RawPage h (Fin n)×Option (List RawLine)
def renderScripts (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hits:List (SerialHit h (Fin n)))
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) : List (MatrixPage h n)×ℕ :=
  let s:=stampRecords 0 z.2.key.scripts
  let r:=wholeList (fun a:z.2.key.Script×ℕ=>emitRecord H rows o z a.1 hr hz G g hits) s.1
  let v:=mapRecords (fun a=>(Sigma.mk z a.1,a.2)) r.1
  (v.1,s.2+r.2+v.2+6)
theorem renderScripts_read (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    (renderScripts H rows o z hits hr hz G g).1.map (fun p=>(inputOf o p.1,p.2.map wordsRead))=
      z.2.key.scripts.map (fun s=>let i:Input h (Fin n):=⟨serialMean o z,s⟩
        (i,(program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange i).map Code.rationalRows)) := by
  let f:=fun s:z.2.key.Script=>let i:Input h (Fin n):=⟨serialMean o z,s⟩
    (i,(program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange i).map Code.rationalRows)
  simp only [renderScripts,mapRecords_val,wholeList_val,stampRecords_val,List.map_map,Function.comp_def,emit_matrix_exact H rows o z _ hr hz G g hg hn hits F]
  change z.2.key.scripts.zipIdx.map (fun p=>f p.1)=z.2.key.scripts.map f
  calc _ = (z.2.key.scripts.zipIdx.map Prod.fst).map f := by rw [List.map_map];rfl
       _ = _ := by rw [List.zipIdx_map_fst]
def renderAll (H:Diagram V E) (h n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n))
    (g:Represents (flatAdj bits) G) (len:bits.length=n^2) : List (MatrixPage h n)×ℕ := by
  let cells:=tapeCells n bits;let r:=fullTape h n bits o
  have hr:cells.1.length≤n^2:=(tapeCells_work n bits len.le).1.le
  have rg:Represents (edgeVal (rowEdge cells.1)) G:=by rw [show edgeVal (rowEdge cells.1)=flatAdj bits from tapeCells_eq ..];exact g
  let f:=fun (p:{a // a∈r.1})=>renderScripts H cells.1 o p.val.1 p.val.2 hr (cache_name h n bits o p.val p.property) G rg
  let t:=emitBlocks f r.1.attach;let time:=cells.2+r.2+r.1.length+t.2+8
  -- Conservative serial address-bit allowance: every emitted cell is
  -- visited, hence its address fits below source length plus total work.
  exact (t.1,time*(time+n+2))
private theorem observe_attach {A B C:Type} (l:List A) (f:{a//a∈l}→List B×ℕ) (v:B→C) (g:A→List C)
    (ok:∀i,(f i).1.map v = g i.val) : (emitBlocks f l.attach).1.map v=l.flatMap g := by
  simp only [emitBlocks_val,List.map_flatMap,ok]
  calc _ = (l.attach.map Subtype.val).flatMap g := by rw [List.flatMap_map]
       _ = _ := by rw [List.attach_map_subtype_val]
theorem all_physical_code_tables (H:Diagram V E) (h n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n))
    (g:Represents (flatAdj bits) G) (hg:G.Connected) (len:bits.length=n^2) (hn:2≤n) :
    (renderAll H h n bits o G g len).1.map (fun p=>(inputOf o p.1,p.2.map wordsRead))=
      (pages ((Executable.stock h).serial o (List.finRange n))).map (fun i=>(i,(program (H₀:=H) (flatAdj bits) o
        (List.finRange n) List.mem_finRange i).map Code.rationalRows)) := by
  let cells:=tapeCells n bits;let r:=fullTape h n bits o;let src:=List.finRange n
  have hr:cells.1.length≤n^2:=(tapeCells_work n bits len.le).1.le
  have rg:Represents (edgeVal (rowEdge cells.1)) G:=by rw [show edgeVal (rowEdge cells.1)=flatAdj bits from tapeCells_eq ..];exact g
  obtain ⟨_,K⟩:=all_serial_tree_records h;have A:=K n bits o G len g hg hn
  let f:=fun (p:{a//a∈r.1})=>renderScripts H cells.1 o p.val.1 p.val.2 hr (cache_name h n bits o p.val p.property) G rg
  let v:=fun p:MatrixPage h n=>(inputOf o p.1,p.2.map wordsRead)
  let C:=fun i:Input h (Fin n)=>(i,(program (H₀:=H) (flatAdj bits) o src List.mem_finRange i).map Code.rationalRows)
  let gs:=fun (p:SerialCell h (Fin n)×List (SerialHit h (Fin n)))=>p.1.2.key.scripts.map (fun s=>C ⟨serialMean o p.1,s⟩)
  have each (p:{a//a∈r.1}):(f p).1.map v=gs p.val:=by
    have B:=A.2.2 p.val p.property
    rw [←tapeCells_eq n bits] at B
    have R:=renderScripts_read H cells.1 o p.val.1 hr (cache_name h n bits o _ p.property) G rg hg hn p.val.2 B
    let observe:=fun (adj:Adj (Fin n))=>p.val.1.2.key.scripts.map (fun s=>let i:Input h (Fin n):=⟨serialMean o p.val.1,s⟩
      (i,(program (H₀:=H) adj o (List.finRange n) List.mem_finRange i).map Code.rationalRows))
    exact R.trans (congrArg observe (tapeCells_eq n bits))
  calc _ = r.1.flatMap gs := observe_attach r.1 f v gs each
       _ = (pages (r.1.map (fun c=>serialMean o c.1))).map C := orderedPages r.1 o C
       _ = _ := congrArg (fun names=>(pages names).map C) A.2.1
#print axioms all_physical_code_tables
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


