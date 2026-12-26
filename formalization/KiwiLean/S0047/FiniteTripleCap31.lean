import KiwiLean.S0047.FiniteTripleFive

/-! The three lower bands of the degree-31 witness. The second uses a nontrivial two-row target. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


namespace Degree31

theorem upper : Packet 64 4 9 [9,6,5] [9,3,3,3,2] := by
  have P := (rectangle (D:=64) (h:=9) (b:=1) (by decide) (by decide)).stack
    (adjacent (D:=64) (h:=5) (by decide) (by decide)) (by decide) (by decide) (by decide)
  exact P

theorem lower1 : Lower [3,3,2,1,1,1] [6,1,1,1,1,1] := by
  apply lower_join (s:=[3,1,1]) (b:=[1,1,1,1,1]) (v:=[6]) (by decide) (by decide)
    (by decide) (by decide)
  apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [columnShape_rowLen]
  decide

theorem lower2 : Lower [3,3,2,1,1,1] [6,2,1,1,1] := by
  apply lower_join (s:=[3,1,1]) (b:=[2,1,1,1]) (v:=[6]) (by decide) (by decide)
    (by decide) (by decide)
  apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [columnShape_rowLen]
  decide

theorem cap1 : Cap 21 [9,3,3,3,2] 6 1 4 :=
  ⟨by decide,by decide,[9,6,5],[3,3,2,1,1,1],4,9,by decide,rfl,rfl,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper,lower1⟩

theorem cap2 : Cap 21 [9,3,3,3,2] 6 2 3 :=
  ⟨by decide,by decide,[9,6,5],[3,3,2,1,1,1],4,9,by decide,rfl,rfl,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper,lower2⟩


theorem upper5 : Packet 64 4 9 [9,6,5] [9,4,4,3] :=
  (rectangle (D:=64) (h:=9) (b:=1) (by decide) (by decide)).stack
    (adjacent_three (D:=64) (by decide)) (by decide) (by decide) (by decide)

theorem lower5 : Lower [3,3,2,1,1,1] [5,1,1,1,1,1,1] := by
  apply lower_join (s:=[3,1,1]) (b:=[1,1,1,1,1]) (v:=[5,1]) (by decide) (by decide)
    (by decide) (by decide)
  apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [columnShape_rowLen]
  decide

theorem cap5 : Cap 21 [9,4,4,3] 5 1 5 :=
  ⟨by decide,by decide,[9,6,5],[3,3,2,1,1,1],4,9,by decide,rfl,rfl,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper5,lower5⟩

#print axioms cap5
end Degree31

end
end KiwiLean.S0047.FiniteCore.TripleCap
