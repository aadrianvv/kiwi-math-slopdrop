import KiwiLean.R412.SearchStaticInputStock
import KiwiLean.R412.SearchStaticBareSource
import KiwiLean.R412.SearchStaticOriginalDeckCore
/-! Full LP-deck façade. Its sole variable source input is n and its
row-major adjacency tape; even the unused choice of base vertex is
canonical on the original at-least-two-vertex domain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter Stretch.Cone.Run SparseMeter
variable {V E:Type}
def printBare (H:Diagram V E) (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (lengthOK:bits.length=n^2) (hn:2≤n) :=
  renderAll H h n bits (firstVertex n hn) (sourceGraph n bits L) (source_is_read n bits L) lengthOK
theorem printBare_original (H:Diagram V E) (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits)
    (len:bits.length=n^2) (hn:2≤n) (connected:(sourceGraph n bits L).Connected) :
    let o:=firstVertex n hn
    (printBare H h n bits L len hn).1.map (fun p=>(inputOf o p.1,p.2.map wordsRead))=
      (pages ((Executable.stock h).serial o (List.finRange n))).map (fun i=>(i,(program (H₀:=H) (flatAdj bits) o
        (List.finRange n) List.mem_finRange i).map Code.rationalRows)) :=
  all_physical_code_tables H h n bits _ _ _ connected len hn
#print axioms printBare_original
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
