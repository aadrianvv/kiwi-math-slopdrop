import KiwiLean.S0047.FiniteTripleCapTransfer

/-! The two lower bands of the degree-29 witness. The second uses a nontrivial two-row target. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


namespace Degree29

theorem upper : Packet 64 4 8 [8,6,5] [8,3,3,3,2] := by
  have P := (rectangle (D:=64) (h:=8) (b:=1) (by decide) (by decide)).stack
    (adjacent (D:=64) (h:=5) (by decide) (by decide)) (by decide) (by decide) (by decide)
  exact P

theorem lower1 : Lower [3,3,2,1,1] [6,1,1,1,1] := by
  apply lower_join (s:=[3,1]) (b:=[1,1,1,1]) (v:=[6]) (by decide) (by decide)
    (by decide) (by decide)
  apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [columnShape_rowLen]
  decide

theorem lower2 : Lower [3,3,2,1,1] [6,2,1,1] := by
  apply lower_join (s:=[3,1]) (b:=[2,1,1]) (v:=[6]) (by decide) (by decide)
    (by decide) (by decide)
  apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [columnShape_rowLen]
  decide

theorem cap1 : Cap 19 [8,3,3,3,2] 6 1 3 :=
  ⟨by decide,by decide,[8,6,5],[3,3,2,1,1],4,8,by decide,rfl,rfl,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper,lower1⟩

theorem cap2 : Cap 19 [8,3,3,3,2] 6 2 2 :=
  ⟨by decide,by decide,[8,6,5],[3,3,2,1,1],4,8,by decide,rfl,rfl,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper,lower2⟩

end Degree29

end
end KiwiLean.S0047.FiniteCore.TripleCap
