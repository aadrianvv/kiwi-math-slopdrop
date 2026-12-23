import KiwiLean.R412.SearchStaticTags
import KiwiLean.R412.SearchForestFullTape
import KiwiLean.R412.SearchStaticBareSource
import KiwiLean.R412.SearchStaticTollAlgebra
/-! Bind the metered universal candidate forest to row-major source bits
once. Row receipts are dependent but erased; the only stored arrays are
the actual source adjacency cells and physically printed forest deck. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
variable {h n:ℕ}
def firstVertex (n:ℕ) (hn:2≤n) : Fin n:=⟨0,by omega⟩
theorem cache_name (h n:ℕ) (bits:List Bool) (o:Fin n) (a:SerialCell h (Fin n)×List (SerialHit h (Fin n)))
    (H:a∈(fullTape h n bits o).1) : a.1∈(storedSerial h (List.finRange n)).1 := by
  simp only [fullTape,wholeList_val] at H
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp H;exact hz
abbrev CacheCell (h n:ℕ):=SerialCell h (Fin n)×List (SerialHit h (Fin n))
structure InputStock (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (o:Fin n) where
  rows:Cells n
  cells:rows.length≤n^2
  truth:edgeVal (rowEdge rows)=flatAdj bits
  deck:List (CacheCell h n)
  row:∀u∈deck,u.1∈(storedSerial h (List.finRange n)).1
  order:deck.map (fun p=>serialMean o p.1)=(Executable.stock h).serial o (List.finRange n)
  tree:∀u∈deck,u.2=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o u.1
  prep:ℕ
def inputStock (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n) (con:(sourceGraph n bits L).Connected) : InputStock h n bits L (firstVertex n hn) := by
  let o:=firstVertex n hn;let a:=tapeCells n bits;let r:=fullTape h n bits o
  have E:edgeVal (rowEdge a.1)=flatAdj bits:=tapeCells_eq ..
  have K:=Classical.choose_spec (all_serial_tree_records h)
  have F:=K n bits o (sourceGraph n bits L) len (source_is_read n bits L) con hn
  exact ⟨a.1,(tapeCells_work n bits len.le).1.le,E,r.1,fun u hu=>cache_name h n bits o u hu,F.2.1,
    fun u hu=>by rw [E];exact F.2.2 u hu,a.2+r.2+r.1.length+8⟩
variable {bits:List Bool} {L:SourceLaws n bits} {o:Fin n}
theorem InputStock.graph (a:InputStock h n bits L o) : Represents (edgeVal (rowEdge a.rows)) (sourceGraph n bits L) := by
  rw [a.truth];exact source_is_read n bits L 
theorem InputStock.length_le (a:InputStock h n bits L o) : a.deck.length≤(n+2)^degree h := by
  have M:=congrArg List.length a.order;rw [List.length_map] at M;rw [M]
  simpa only [Fintype.card_fin] using Executable.serial_polynomial h o (List.finRange n) (by simp)
theorem inputStock_fee (h:ℕ) : ∃k,∀ (n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n) (con:(sourceGraph n bits L).Connected),(inputStock h n bits L len hn con).prep≤(n+2)^k := by
  obtain ⟨d,D⟩:=all_serial_tree_records h
  have M:VisitGrowth id (fun n=>arcEntryCost n (tapeReadCost n)+(n+2)^d+(n+2)^degree h+8):=by
    let N:=Growing.source (id:ℕ→ℕ)
    let read:=3*N^2+2+220*(N+2)^2
    let arcs:=(N+1)^2*(read+10)+N+3
    exact (arcs+(N+2)^d+(N+2)^(degree h)+8).bound
  obtain ⟨k,K⟩:=M;refine ⟨k,?_⟩;intro n bits L len hn con
  let o:=firstVertex n hn;let a:=inputStock h n bits L len hn con
  have C:=(tapeCells_work n bits len.le).2
  have R:=(D n bits o _ len (source_is_read n bits L) con hn).1
  have N:(fullTape h n bits o).1.length≤(n+2)^degree h:=a.length_le
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add C R) N) 8).trans (K n)
#print axioms InputStock.length_le
#print axioms inputStock_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
