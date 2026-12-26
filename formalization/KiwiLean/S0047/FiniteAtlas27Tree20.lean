import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree19

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7952x7850 : directEndpoint [5,4,1,1,1,1] [2,2,2,2,2,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x31402 : directEndpoint [5,4,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-5),([5,4,1,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x7850,node7952x7850,by simp⟩

theorem node5392x7850 : directEndpoint [5,4,2,2] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29968x31402 : directEndpoint [5,4,2,2,1,1] [2,2,2,2,2,2,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1],-16),([5,4,1,1,1,1],9),([5,4,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7504x7850,node7952x7850,node5392x7850,by simp⟩

theorem node128272x125610 : directEndpoint [5,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1,1],25),([5,4,1,1,1,1,1,1],-14),([5,4,2,2,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32080x31402,node32528x31402,node29968x31402,by simp⟩

theorem node7440x7850 : directEndpoint [5,4,2,1,1] [2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21776x31402 : directEndpoint [5,4,2,2,2] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([5,4,2,1,1],-10),([5,4,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x7850,node7440x7850,node5392x7850,by simp⟩

theorem node87312x125610 : directEndpoint [5,4,2,2,2,2] [2,2,2,2,2,2,2,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2],36),([5,4,2,2,1,1],-45),([5,4,2,2,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21840x31402,node29968x31402,node21776x31402,by simp⟩

theorem node480528x502442 : directEndpoint [5,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-70),([5,4,2,2,1,1,1,1],84),([5,4,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x125610,node128272x125610,node87312x125610,by simp⟩

theorem node3838224x4019540 : directEndpoint [5,4,4,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x502442,by simp⟩

theorem node6792x7850 : directEndpoint [4,4,2,2,1] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6800x7850 : directEndpoint [5,3,2,2,1] [2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x31402 : directEndpoint [5,5,2,2,1] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],-20),([5,3,2,2,1],10),([5,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x7850,node6800x7850,node7696x7850,by simp⟩

theorem node6816x7850 : directEndpoint [6,2,2,2,1] [2,2,2,2,2,1,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27168x31402 : directEndpoint [6,4,2,2,1] [2,2,2,2,2,2,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],-20),([6,2,2,2,1],-9),([6,4,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x7850,node6816x7850,node7712x7850,by simp⟩

theorem node108576x125610 : directEndpoint [6,6,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1],45),([6,4,2,2,1],-45),([6,6,1,1,1],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27152x31402,node27168x31402,node30752x31402,by simp⟩

theorem node27264x31402 : directEndpoint [8,2,2,2,1] [2,2,2,2,2,2,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node108672x125610 : directEndpoint [8,4,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1],-45),([8,2,2,2,1],-14),([8,4,1,1,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27168x31402,node27264x31402,node30848x31402,by simp⟩

theorem node434304x502442 : directEndpoint [8,6,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1],-126),([8,4,2,2,1],-84),([8,6,1,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108576x125610,node108672x125610,node123008x125610,by simp⟩

theorem node3285120x4019540 : directEndpoint [8,6,4,3,1] [3,2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x502442,by simp⟩

theorem node122822784x128625296 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,2,2,2,2,2,2,2,2,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],280),([8,6,4,3,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4019540,node3285120x4019540,by simp⟩

theorem pass128625296 : sourceCheck [5,3,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128625296]
  decide +kernel

theorem node14628x16382 : directEndpoint [3,3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1485 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x65530 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3124 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-3564),([3,3,3,1,1,1,1,1],-1925),([3,3,3,3,1,1],-1485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16382,node16164x16382,node14628x16382,by simp⟩

theorem node10532x16382 : directEndpoint [3,3,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-858 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43300x65530 : directEndpoint [3,3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2112 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-1485),([3,3,3,3,1,1],-1485),([3,3,3,3,2],-858)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16382,node14628x16382,node10532x16382,by simp⟩

theorem node239908x262122 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-10692 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],5456),([3,3,3,3,1,1,1,1],3124),([3,3,3,3,2,2],2112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65530,node63780x65530,node43300x65530,by simp⟩

theorem node15632x16382 : directEndpoint [5,4,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2079 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65530 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-3135),([5,4,2,1,1,1],-2079)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16382,node15632x16382,by simp⟩

theorem node61712x65530 : directEndpoint [5,4,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262122 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1232 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],1232),([5,4,2,1,1,1,1,1],-1056),([5,4,4,1,1,1],-1056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65530,node64784x65530,node61712x65530,by simp⟩

theorem node37136x65530 : directEndpoint [5,4,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1452 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x262122 : directEndpoint [5,4,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],1232),([5,4,4,3],1452)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65530,node37136x65530,by simp⟩

theorem node3838224x4193960 : directEndpoint [5,4,4,3,2,2,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-12584 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-10692),([5,3,2,2,2,2,1,1],-880),([5,4,4,1,1,1,1,1],-1232),([5,4,4,3,2],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262122,node240272x262122,node258320x262122,node168208x262122,by simp⟩

theorem node51336x65530 : directEndpoint [4,4,4,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1452 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x262122 : directEndpoint [5,5,4,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-220 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],1452),([5,5,4,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x65530,node57872x65530,by simp⟩

theorem node51488x65530 : directEndpoint [6,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x65530 : directEndpoint [8,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x262122 : directEndpoint [8,3,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],-1056),([8,3,2,2,1],-1056),([8,3,3,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x65530,node54400x65530,node58496x65530,by simp⟩

theorem node139392x262122 : directEndpoint [8,6,4] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (10692 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4193960 : directEndpoint [8,6,4,3,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-12584 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-220),([8,3,3,3,1],1232),([8,6,2,1,1],880),([8,6,4],10692)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262122,node205952x262122,node237696x262122,node139392x262122,by simp⟩

theorem node122822784x134206736 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (25168 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-12584),([8,6,4,3,1],-12584)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4193960,node3285120x4193960,by simp⟩

theorem pass134206736 : sourceCheck [5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134206736]
  decide +kernel

theorem node14628x16362 : directEndpoint [3,3,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-81 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x65450 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (204 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-228),([3,3,3,1,1,1,1,1],-105),([3,3,3,3,1,1],-81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16362,node16164x16362,node14628x16362,by simp⟩

theorem node43300x65450 : directEndpoint [3,3,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-81),([3,3,3,3,1,1],-81),([3,3,3,3,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16362,node14628x16362,node10532x16362,by simp⟩

theorem node239908x261802 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-708 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],384),([3,3,3,3,1,1,1,1],204),([3,3,3,3,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65450,node63780x65450,node43300x65450,by simp⟩

theorem node15632x16362 : directEndpoint [5,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-147 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65450 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (376 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],229),([5,4,2,1,1,1],-147)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16362,node15632x16362,by simp⟩

theorem node12560x16362 : directEndpoint [5,4,4,1] [2,2,2,1,1,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x65450 : directEndpoint [5,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-184 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1],16),([5,4,2,1,1,1],-147),([5,4,4,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15504x16362,node15632x16362,node12560x16362,by simp⟩

theorem node258320x261802 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (728 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-168),([5,4,2,1,1,1,1,1],376),([5,4,4,1,1,1],-184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65450,node64784x65450,node61712x65450,by simp⟩

theorem node37136x65450 : directEndpoint [5,4,4,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x261802 : directEndpoint [5,4,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-168),([5,4,4,3],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65450,node37136x65450,by simp⟩

theorem node3838224x4188840 : directEndpoint [5,4,4,3,2,2,1,1] [4,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1400 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-708),([5,3,2,2,2,2,1,1],1240),([5,4,4,1,1,1,1,1],728),([5,4,4,3,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261802,node240272x261802,node258320x261802,node168208x261802,by simp⟩

theorem node12872x16362 : directEndpoint [4,3,3,3,1] [2,2,2,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51336x65450 : directEndpoint [4,4,4,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-21),([4,4,4,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16362,node14472x16362,by simp⟩

theorem node205328x261802 : directEndpoint [5,5,4,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],-28),([5,5,4,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x65450,node57872x65450,by simp⟩

theorem node13600x16362 : directEndpoint [6,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (147 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51488x65450 : directEndpoint [6,3,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-184 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-21),([6,3,2,2,1],147),([6,3,3,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16362,node13600x16362,node14624x16362,by simp⟩

theorem node54400x65450 : directEndpoint [8,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (376 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],147),([8,3,1,1,1],-229)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13600x16362,node15488x16362,by simp⟩

theorem node205952x261802 : directEndpoint [8,3,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-728 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],-184),([8,3,2,2,1],376),([8,3,3,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x65450,node54400x65450,node58496x65450,by simp⟩

theorem node34848x65450 : directEndpoint [6,6,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node34944x65450 : directEndpoint [8,4,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (204 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x261802 : directEndpoint [8,6,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (708 : ℤ) := by
  refine certified_endpoint [([6,6,4],120),([8,4,4],204),([8,6,2],384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34848x65450,node34944x65450,node41088x65450,by simp⟩

theorem node3285120x4188840 : directEndpoint [8,6,4,3,1] [4,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1400 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-140),([8,3,3,3,1],-728),([8,6,2,1,1],-1240),([8,6,4],708)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x261802,node205952x261802,node237696x261802,node139392x261802,by simp⟩

theorem node122822784x134042896 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2800 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],1400),([8,6,4,3,1],1400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4188840,node3285120x4188840,by simp⟩

theorem pass134042896 : sourceCheck [5,4,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042896]
  decide +kernel

theorem node14628x16042 : directEndpoint [3,3,3,3,1,1] [2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x64170 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-28),([3,3,3,1,1,1,1,1],3),([3,3,3,3,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16042,node16164x16042,node14628x16042,by simp⟩

theorem node43300x64170 : directEndpoint [3,3,3,3,2,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-5),([3,3,3,3,1,1],-5),([3,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16042,node14628x16042,node10532x16042,by simp⟩

theorem node239908x256682 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],48),([3,3,3,3,1,1,1,1],36),([3,3,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64170,node63780x64170,node43300x64170,by simp⟩

theorem node15632x16042 : directEndpoint [5,4,2,1,1,1] [2,2,2,2,2,1,1,1,1] = (-23 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x64170 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],25),([5,4,2,1,1,1],-23)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16042,node15632x16042,by simp⟩

theorem node12560x16042 : directEndpoint [5,4,4,1] [2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x64170 : directEndpoint [5,4,4,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1],48),([5,4,2,1,1,1],-23),([5,4,4,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15504x16042,node15632x16042,node12560x16042,by simp⟩

theorem node258320x256682 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-80),([5,4,2,1,1,1,1,1],48),([5,4,4,1,1,1],-96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64170,node64784x64170,node61712x64170,by simp⟩

theorem node37136x64170 : directEndpoint [5,4,4,3] [2,2,2,2,2,2,1,1,1,1] = (60 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x256682 : directEndpoint [5,4,4,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-80),([5,4,4,3],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x64170,node37136x64170,by simp⟩

theorem node3838224x4106920 : directEndpoint [5,4,4,3,2,2,1,1] [4,2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-84),([5,3,2,2,2,2,1,1],0),([5,4,4,1,1,1,1,1],224),([5,4,4,3,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x256682,node240272x256682,node258320x256682,node168208x256682,by simp⟩

theorem node12872x16042 : directEndpoint [4,3,3,3,1] [2,2,2,2,2,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51336x64170 : directEndpoint [4,4,4,3,1] [2,2,2,2,2,2,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-25),([4,4,4,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16042,node14472x16042,by simp⟩

theorem node205328x256682 : directEndpoint [5,5,4,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],60),([5,5,4,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x64170,node57872x64170,by simp⟩

theorem node13600x16042 : directEndpoint [6,3,2,2,1] [2,2,2,2,2,1,1,1,1] = (23 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51488x64170 : directEndpoint [6,3,3,3,1] [2,2,2,2,2,2,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-25),([6,3,2,2,1],23),([6,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16042,node13600x16042,node14624x16042,by simp⟩

theorem node54400x64170 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],23),([8,3,1,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13600x16042,node15488x16042,by simp⟩

theorem node205952x256682 : directEndpoint [8,3,3,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],-96),([8,3,2,2,1],48),([8,3,3,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x64170,node54400x64170,node58496x64170,by simp⟩

theorem node34848x64170 : directEndpoint [6,6,4] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node34944x64170 : directEndpoint [8,4,4] [2,2,2,2,2,2,1,1,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x256682 : directEndpoint [8,6,4] [2,2,2,2,2,2,2,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([6,6,4],0),([8,4,4],36),([8,6,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34848x64170,node34944x64170,node41088x64170,by simp⟩

theorem node3285120x4106920 : directEndpoint [8,6,4,3,1] [4,2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-140),([8,3,3,3,1],-224),([8,6,2,1,1],0),([8,6,4],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x256682,node205952x256682,node237696x256682,node139392x256682,by simp⟩

theorem node122822784x131421456 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,2,2,2,2,2,2,2,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],280),([8,6,4,3,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4106920,node3285120x4106920,by simp⟩

theorem pass131421456 : sourceCheck [5,4,2,2,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131421456]
  decide +kernel

theorem node14628x10922 : directEndpoint [3,3,3,3,1,1] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x43690 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-84),([3,3,3,1,1,1,1,1],63),([3,3,3,3,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x10922,node16164x10922,node14628x10922,by simp⟩

theorem node43300x43690 : directEndpoint [3,3,3,3,2,2] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-105),([3,3,3,3,1,1],-105),([3,3,3,3,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x10922,node14628x10922,node10532x10922,by simp⟩

theorem node239908x174762 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (-756 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],224),([3,3,3,3,1,1,1,1],252),([3,3,3,3,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43690,node63780x43690,node43300x43690,by simp⟩

theorem node15632x10922 : directEndpoint [5,4,2,1,1,1] [2,2,2,2,2,2,2] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x43690 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (-56 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-35),([5,4,2,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x10922,node15632x10922,by simp⟩

theorem node12560x10922 : directEndpoint [5,4,4,1] [2,2,2,2,2,2,2] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x43690 : directEndpoint [5,4,4,1,1,1] [2,2,2,2,2,2,2,2] = (168 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1],-112),([5,4,2,1,1,1],21),([5,4,4,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15504x10922,node15632x10922,node12560x10922,by simp⟩

theorem node258320x174762 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (-504 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],280),([5,4,2,1,1,1,1,1],-56),([5,4,4,1,1,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43690,node64784x43690,node61712x43690,by simp⟩

theorem node37136x43690 : directEndpoint [5,4,4,3] [2,2,2,2,2,2,2,2] = (-140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x174762 : directEndpoint [5,4,4,3,2] [2,2,2,2,2,2,2,2,2] = (-420 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],280),([5,4,4,3],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43690,node37136x43690,by simp⟩

theorem node3838224x2796200 : directEndpoint [5,4,4,3,2,2,1,1] [4,2,2,2,2,2,2,2,2,2] = (-840 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-756),([5,3,2,2,2,2,1,1],840),([5,4,4,1,1,1,1,1],-504),([5,4,4,3,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x174762,node240272x174762,node258320x174762,node168208x174762,by simp⟩

theorem node12872x10922 : directEndpoint [4,3,3,3,1] [2,2,2,2,2,2,2] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51336x43690 : directEndpoint [4,4,4,3,1] [2,2,2,2,2,2,2,2] = (-140 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],35),([4,4,4,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x10922,node14472x10922,by simp⟩

theorem node205328x174762 : directEndpoint [5,5,4,3,1] [2,2,2,2,2,2,2,2,2] = (420 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],-140),([5,5,4,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x43690,node57872x43690,by simp⟩

theorem node13600x10922 : directEndpoint [6,3,2,2,1] [2,2,2,2,2,2,2] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51488x43690 : directEndpoint [6,3,3,3,1] [2,2,2,2,2,2,2,2] = (168 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],35),([6,3,2,2,1],-21),([6,3,3,1,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x10922,node13600x10922,node14624x10922,by simp⟩

theorem node54400x43690 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,2,2,2] = (-56 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],-21),([8,3,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13600x10922,node15488x10922,by simp⟩

theorem node205952x174762 : directEndpoint [8,3,3,3,1] [2,2,2,2,2,2,2,2,2] = (504 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],168),([8,3,2,2,1],-56),([8,3,3,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x43690,node54400x43690,node58496x43690,by simp⟩

theorem node34848x43690 : directEndpoint [6,6,4] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node34944x43690 : directEndpoint [8,4,4] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x174762 : directEndpoint [8,6,4] [2,2,2,2,2,2,2,2,2] = (756 : ℤ) := by
  refine certified_endpoint [([6,6,4],280),([8,4,4],252),([8,6,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34848x43690,node34944x43690,node41088x43690,by simp⟩

theorem node3285120x2796200 : directEndpoint [8,6,4,3,1] [4,2,2,2,2,2,2,2,2,2] = (-840 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],420),([8,3,3,3,1],504),([8,6,2,1,1],-840),([8,6,4],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x174762,node205952x174762,node237696x174762,node139392x174762,by simp⟩

theorem node122822784x89478416 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,2,2,2,2,2,2,2,2,2] = (1680 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-840),([8,6,4,3,1],-840)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2796200,node3285120x2796200,by simp⟩

theorem pass89478416 : sourceCheck [5,4,2,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89478416]
  decide +kernel

#print axioms pass89478416
end
end KiwiLean.S0047.FiniteAtlas27
