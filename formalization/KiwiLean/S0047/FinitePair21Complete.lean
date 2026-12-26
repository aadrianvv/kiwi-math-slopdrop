import KiwiLean.S0047.FinitePair21Large

namespace KiwiLean.S0047.FiniteCore.Pieces.Rect21
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem partials : ((quickPartitionRows 21 21).map (twoSigns 21 u v)).sum =
    (195473944748960317440000,197006673014111600640000) := by
  have E : quickPartitionRows 21 21 = rows0++rows1++rows2++rows3++rows4++rows5++rows6++rows7++rows8++rows9++rows10++rows11++rows12++rows13++rows14++rows15 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair0,pair1,pair2,pair3,pair4,pair5,pair6,pair7,pair8,pair9,pair10,pair11,pair12,pair13,pair14,pair15]
  decide +kernel

theorem rectangle : Both (rowsShape [8,6,4,2,1]) (columnShape [7,7,7]) :=
  dual (n:=21) [8,6,4,2,1] [7,7,7] [3,3,3,3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices partials (by decide) (by decide))

#print axioms rectangle
end
end KiwiLean.S0047.FiniteCore.Pieces.Rect21
