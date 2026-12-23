import KiwiLean.R412.SearchStaticPositiveCopy
import KiwiLean.R412.SearchStaticSparseKernel
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
variable {h k n:ℕ} {V E:Type}
theorem raw_shape {X I E L:Type} {n:E→ℕ} {m N:ℕ} (p:Ports X I E L n) (a:Addr X I n N m)
    (K d l:Word) (scale:ℕ→Word×ℕ) (rows:List (RawMatrix.Rows X I L n N m)) (P:∀j,0<value (scale j).1) :
    let v:=(rawRows p a K d l scale rows).1
    v.length=rows.length ∧ ∀t∈v,t.cells.length=m ∧ positiveLine t := by
  let v:=wireRows p a K d l scale rows
  have C:v.1.length=rows.length:=by simp [v,wireRows,wholeList_val]
  have F:=intoRaw_shape v.1 (by
    intro z hz;simp only [v,wireRows,wholeList_val] at hz
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz
    exact emitLine_shape (gather p a i).1.1 (gather p a i).1.2 K d l scale (rhsCode p i).1 P)
  exact ⟨F.1.trans C,F.2⟩
#print axioms raw_shape
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
