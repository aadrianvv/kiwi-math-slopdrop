import KiwiLean.S0047.FiniteTripleGapEight
import KiwiLean.S0047.FinitePiece43Predicate

namespace KiwiLean.S0047.FiniteCore.FortyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open TripleCap

theorem stocked : ∀ p ∈ supplies, Middle 33 p.1 p.2.1 p.2.2 := by
  simp only [supplies,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,by simp⟩
  · refine ⟨by decide,[10,8,6],[3,2,2,1,1],[10,3,3,2,6],19,rfl,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
      by decide,gap_tops (ds:=[3,3,2]) (by decide) (by decide),?_⟩
    apply lower_join (s:=[2,1]) (b:=[2,1]) (v:=[6]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,[10,8,6],[3,2,2,1,1],[10,4,4,6],19,rfl,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
      by decide,gap_tops (ds:=[4,4]) (by decide) (by decide),?_⟩
    apply lower_join (s:=[2,1]) (b:=[1,1,1]) (v:=[5,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,[10,8,6],[3,2,2,1,1],[10,4,4,6],19,rfl,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
      by decide,gap_tops (ds:=[4,4]) (by decide) (by decide),?_⟩
    apply lower_join (s:=[2,1]) (b:=[2,1]) (v:=[5,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,[10,8,6],[3,2,2,1,1],[10,8,6],19,rfl,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
      by decide,gap_tops (ds:=[8]) (by decide) (by decide),?_⟩
    apply lower_join (s:=[2,1]) (b:=[2,1]) (v:=[4,2]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide

#print axioms stocked

end
end KiwiLean.S0047.FiniteCore.FortyThree
