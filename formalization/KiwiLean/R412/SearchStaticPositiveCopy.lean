import KiwiLean.R412.SearchStaticRawAdapter
/-! Genuine positivity of every manually written raw denominator and the
literal length of its allocated dense coordinate list. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter
variable {m:ℕ} {I:Type}
def positiveLine (a:RawLine) := a.rhs.valid ∧ ∀q∈a.cells,q.valid
theorem emitLine_shape (p q:List (Fin m)) (K d l:Word) (scale:ℕ→Word×ℕ) (tag:RHS) (P:∀j,0<value (scale j).1) :
    let a:=(emitLine p q K d l scale tag).1
    a.coefs.length=m ∧ a.rhs.valid ∧ ∀z∈a.coefs,z.2.valid := by
  refine ⟨?_,makeRHS_valid K d l scale P tag,?_⟩
  · simp only [emitLine,mapRecords_val,List.length_map,writeCoeffs,wholeList_val,physicalRange_val,List.length_finRange]
  · simp only [emitLine,mapRecords_val]
    intro z h;obtain ⟨y,_,rfl⟩:=List.mem_map.mp h
    change 0<value [true];decide
theorem intoRaw_shape (l:List (I×WireLine m)) (P:∀z∈l,z.2.coefs.length=m ∧ z.2.rhs.valid ∧ ∀q∈z.2.coefs,q.2.valid) :
    (intoRaw l).1.length=l.length ∧ ∀t∈(intoRaw l).1,t.cells.length=m ∧ positiveLine t := by
  rw [intoRaw_val];refine ⟨List.length_map _,?_⟩
  intro t ht;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
  have B:=P z hz
  refine ⟨(List.length_map _).trans B.1,B.2.1,?_⟩
  intro q hq;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hq;exact B.2.2 j hj
#print axioms emitLine_shape
#print axioms intoRaw_shape
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
