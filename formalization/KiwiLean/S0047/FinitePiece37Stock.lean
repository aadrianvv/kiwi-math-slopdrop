import KiwiLean.S0047.FiniteTriplePackets37
import KiwiLean.S0047.FinitePiece37Predicate

namespace KiwiLean.S0047.FiniteCore.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

open TripleCap

theorem stocked : ∀ p ∈ supplies, Band 27 p.1 p.2.1 p.2.2 := by
  simp only [supplies,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.five,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[1,1,1,1,1,1,1,1]) (v:=[6]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.five,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[2,1,1,1,1,1,1]) (v:=[6]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.five,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[2,2,1,1,1,1]) (v:=[6]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.four,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[1,1,1,1,1,1,1,1]) (v:=[5,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.four,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[2,1,1,1,1,1,1]) (v:=[5,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.four,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[2,2,1,1,1,1]) (v:=[5,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.three,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[2,2,1,1,1,1]) (v:=[4,1,1]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  · refine ⟨by decide,by decide,[10,7,6],[3,3,3,2,1,1,1],5,10,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,Degree37.three,?_⟩
    apply lower_join (s:=[3,3,1,1]) (b:=[2,2,1,1,1,1]) (v:=[4,2]) (by decide) (by decide)
      (by decide) (by decide)
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide

#print axioms stocked

end
end KiwiLean.S0047.FiniteCore.ThirtySeven
