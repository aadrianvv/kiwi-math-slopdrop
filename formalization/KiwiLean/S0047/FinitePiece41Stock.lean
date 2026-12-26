import KiwiLean.S0047.FiniteTripleMiddlePackets
import KiwiLean.S0047.FinitePiece41Predicate

namespace KiwiLean.S0047.FiniteCore.FortyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open TripleCap

theorem stocked : ∀ p ∈ supplies, Middle 31 p.1 p.2.1 p.2.2 := by
  simp only [supplies,List.forall_mem_cons]
  refine ⟨?_,?_,by simp⟩
  · refine ⟨by decide,[10,7,6],[3,2,1,1,1],[10,4,3,3,3],10,rfl,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
      by decide,five_tops (by decide) (by decide),?_⟩
    apply lower_join (s:=[1,1]) (b:=[1,1]) (v:=[6]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,[10,7,6],[3,2,1,1,1],[10,5,4,4],10,rfl,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
      by decide,four_tops (by decide) (by decide),?_⟩
    apply lower_join (s:=[1,1]) (b:=[1,1]) (v:=[5,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide

#print axioms stocked

end
end KiwiLean.S0047.FiniteCore.FortyOne
