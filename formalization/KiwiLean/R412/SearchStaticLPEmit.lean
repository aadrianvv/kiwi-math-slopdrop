import KiwiLean.R412.SearchStaticSparseCap
import KiwiLean.R412.SearchStaticLPColumns
import KiwiLean.R412.SearchStaticRhsBits
import KiwiLean.R412.SearchPrintedLP
/-! Serialize the sparse coordinate tests in the original visit/column order,
preserving duplicate occurrences, using physical signed words on both sides.
Source-dependent seed/guard materialization is costed in separate modules. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
variable {X I E L A:Type} {n:E→ℕ} {N m:ℕ} [DecidableEq X] [DecidableEq I]
structure WireLine (m:ℕ) where
  rhs:WireQ
  coefs:List (Fin m×WireQ)
def upright (s:Signed) : WireQ := ⟨s,[true]⟩
theorem upright_val (s:Signed) : (upright s).read=(s.read:ℚ) := by simp [upright,WireQ.read,value]
def emitLine (p q:List (Fin m)) (K den len:Word) (scale:ℕ→Word×ℕ) (r:RHS) :=
  let a:=makeRHS K den len scale r;let b:=writeCoeffs p q
  let c:=mapRecords (fun z=>(z.1,upright z.2)) b.1
  ((⟨a.1,c.1⟩:WireLine m),a.2+b.2+c.2+5)
def emitMatrix (T:RawMatrix X I L E n) (J:RawMatrix.Columns X I n N ↪ Fin m)
    (K den len:Word) (scale:ℕ→Word×ℕ) (visit:List (RawMatrix.Rows X I L n N m)) :=
  wholeList (fun i=>let s:=T.tests J i;emitLine s.left s.right K den len scale (rhsName T.graph T.paired i)) visit
def WireLine.decode (l:WireLine m) := (l.rhs.read,l.coefs.map (fun p=>(p.1,p.2.read)))
theorem emitLine_val (a:SparseRow m) (K den len:Word) (scale:ℕ→Word×ℕ) (r:RHS) :
    (emitLine a.left a.right K den len scale r).1.decode =
    (r.read (value K:ℚ) (fun j=>(value (scale j).1:ℚ)) (value den) (value len),
     (List.finRange m).map (fun j=>(j,a.coeff j))) := by
  apply Prod.ext
  · exact makeRHS_val ..
  · simp only [emitLine,WireLine.decode,mapRecords_val,List.map_map]
    change (writeCoeffs a.left a.right).1.map (fun p=>(p.1,(upright p.2).read))=_
    simp only [upright_val];exact writeCoeffs_val a
theorem emitMatrix_val (T:RawMatrix X I L E n) (J:RawMatrix.Columns X I n N ↪ Fin m)
    (K den len:Word) (scale:ℕ→Word×ℕ) (visit:List (RawMatrix.Rows X I L n N m))
    (hK:(value K:ℚ)=T.K) (hd:value den=T.den) (hl:value len=T.labels.length) (hS:∀j,(value (scale j).1:ℚ)=T.scale j) :
    (emitMatrix T J K den len scale visit).1.map (fun p=>(p.1,p.2.decode))=
    visit.map (fun i=>(i,(T.compile J).rhs i,(List.finRange m).map (fun j=>(j,(T.compile J).row i j)))) := by
  rw [emitMatrix,wholeList_val,List.map_map]
  apply List.map_congr_left;intro i _
  change (i,(emitLine _ _ _ _ _ _ _).1.decode)=_
  rw [emitLine_val,hK,hd,hl,funext hS,←rhs_of_test];rfl
def rowBill (m l w c:ℕ) := rhsTicks w c+(8*(m+1)^2+(1+m*(colCap m l+4))+3)+(4*m+1)+5
theorem emitLine_work (p q:List (Fin m)) (K den len:Word) (scale:ℕ→Word×ℕ) (r:RHS) (l w c:ℕ)
    (hp:p.length≤l) (hq:q.length≤l) (h4:4≤w) (hK:K.length≤w) (hd:den.length≤w) (hl:len.length≤w)
    (H:∀j,(scale j).1.length≤w ∧ (scale j).2≤c) :
    (emitLine p q K den len scale r).2≤rowBill m l w c := by
  have B:=writeCoeffs_work p q l hp hq
  have A:=makeRHS_work K den len scale w c h4 hK hd hl H r
  let v:=writeCoeffs p q
  have V:v.1.length=m := by simp only [v,writeCoeffs,wholeList_val,List.length_map,physicalRange_val,List.length_finRange]
  dsimp only [emitLine];rw [mapRecords_cost,show (writeCoeffs p q).1.length=m from V]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add A B) _) 5
#print axioms emitMatrix_val
#print axioms emitLine_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
