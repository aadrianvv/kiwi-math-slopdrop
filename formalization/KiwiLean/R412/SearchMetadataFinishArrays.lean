import KiwiLean.R412.SearchMetadataDenseTabulator
import KiwiLean.R412.SearchForestRawBits
/-! Runtime finish geometry is four explicitly allocated finite
arrays. Every subsequent primitive topology/placement call is exactly
one dense array read; the original adjacency is the actual input tape. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
variable {n e f y z v:ℕ}
structure EdgeCell (n f:ℕ) where
  left:Fin n
  right:Fin n
  closed:Bool
  piece:Fin f
structure GapCell (n z y:ℕ) where
  src:Fin n ⊕ Fin z
  dst:Fin n ⊕ Fin z
  a:Fin y
  b:Fin y
structure FinishArrays (n e f y z v:ℕ) where
  edge:DenseField e (EdgeCell n f)
  gap:DenseField f (GapCell n z y)
  vertex:DenseField y (Fin n ⊕ Fin z)
  input:DenseField v (Fin n ⊕ Fin z)
def fillFinish (k:ℕ) (ed:Fin e→EdgeCell n f×ℕ) (gp:Fin f→GapCell n z y×ℕ)
    (ve:Fin y→(Fin n⊕Fin z)×ℕ) (ip:Fin v→(Fin n⊕Fin z)×ℕ): FinishArrays n e f y z v×ℕ :=
  let E:=tabDense e k ed;let F:=tabDense f k gp;let Y:=tabDense y k ve;let V:=tabDense v k ip
  (⟨E.1,F.1,Y.1,V.1⟩,E.2+F.2+Y.2+V.2+8)
def fillBill (e f y v k E F Y V:ℕ):=tabBill e k E+tabBill f k F+tabBill y k Y+tabBill v k V+8
theorem fillFinish_fee (k:ℕ) (ed:Fin e→EdgeCell n f×ℕ) (gp:Fin f→GapCell n z y×ℕ)
    (ve:Fin y→(Fin n⊕Fin z)×ℕ) (ip:Fin v→(Fin n⊕Fin z)×ℕ) (E F Y V:ℕ)
    (he:∀i,(ed i).2≤E) (hf:∀i,(gp i).2≤F) (hy:∀i,(ve i).2≤Y) (hv:∀i,(ip i).2≤V):
    (fillFinish k ed gp ve ip).2≤fillBill e f y v k E F Y V :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (tabDense_fee e k ed E he) (tabDense_fee f k gp F hf)) (tabDense_fee y k ve Y hy))
    (tabDense_fee v k ip V hv)) 8
theorem fillFinish_reads (k:ℕ) (ed:Fin e→EdgeCell n f×ℕ) (gp:Fin f→GapCell n z y×ℕ)
    (ve:Fin y→(Fin n⊕Fin z)×ℕ) (ip:Fin v→(Fin n⊕Fin z)×ℕ) (q:ℕ):
    let a:=(fillFinish k ed gp ve ip).1
    (∀i,(a.edge.atId q i).1=(ed i).1) ∧ (∀i,(a.gap.atId q i).1=(gp i).1) ∧
    (∀i,(a.vertex.atId q i).1=(ve i).1) ∧ ∀i,(a.input.atId q i).1=(ip i).1 :=
  ⟨tabDense_read e k ed q,tabDense_read f k gp q,tabDense_read y k ve q,tabDense_read v k ip q⟩
def FinishArrays.diagram (s:FinishArrays n e f y z v) (k:ℕ): Diagram (Fin y) (Fin f) :=
  ⟨fun i=>(s.gap.atId k i).1.a,fun i=>(s.gap.atId k i).1.b⟩
def finishLookupBill (e f y v k:ℕ):=(3*(e+f+y+v)+2)*(k+1)+k+3
theorem FinishArrays.lookup_fee (s:FinishArrays n e f y z v) (k:ℕ):
    let cap:=finishLookupBill e f y v k
    (∀i,(s.edge.atId k i).2≤cap) ∧ (∀i,(s.gap.atId k i).2≤cap) ∧
    (∀i,(s.vertex.atId k i).2≤cap) ∧ ∀i,(s.input.atId k i).2≤cap := by
  dsimp only [finishLookupBill]
  exact ⟨fun i=>(s.edge.atId_fee k i).trans (by gcongr;omega),
    fun i=>(s.gap.atId_fee k i).trans (by gcongr;omega),
    fun i=>(s.vertex.atId_fee k i).trans (by gcongr;omega),
    fun i=>(s.input.atId_fee k i).trans (by gcongr;omega)⟩
theorem sourceGraph_lookup (bits:List Bool) (bound:bits.length≤v^2):
    ∀ x w:Fin v,(tapeProbe bits x w).1=flatAdj bits x w ∧ (tapeProbe bits x w).2≤tapeReadCost v :=
  tapeProbe_heat bits bound
#print axioms fillFinish_fee
#print axioms fillFinish_reads
#print axioms FinishArrays.lookup_fee
#print axioms sourceGraph_lookup
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
