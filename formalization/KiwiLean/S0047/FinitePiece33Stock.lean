import KiwiLean.S0047.FiniteTripleDouble
import KiwiLean.S0047.FinitePiece33Predicate

namespace KiwiLean.S0047.FiniteCore.ThirtyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open TripleCap

theorem stocked : ∀ p ∈ supplies, Band 23 [9,7,5] p.1 p.2 := by
  simp only [supplies,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[2,2,1,1]) (v:=[4,2]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[2,2,2]) (v:=[4,2]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[3,2,1]) (v:=[4,2]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[3,3]) (v:=[4,2]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[4,2]) (v:=[4,2]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[3,3]) (v:=[5,1]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[3,3]) (v:=[6]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[4,2]) (v:=[6]) (by decide) (by decide) (by decide)
  · refine ⟨by decide,by decide,[9,7,5],[3,3,2,2,1,1],4,9,by decide,rfl,rfl,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper_separate (by decide) (by decide),?_⟩
    exact lower_double (b:=[6]) (v:=[6]) (by decide) (by decide) (by decide)

#print axioms stocked

end
end KiwiLean.S0047.FiniteCore.ThirtyThree
