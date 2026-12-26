import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree10

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node60068x65534 : directEndpoint [3,3,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-19448 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x65534 : directEndpoint [3,3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-14014 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43300x65534 : directEndpoint [3,3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-9438 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x262138 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (42900 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-19448),([3,3,3,3,1,1,1,1],-14014),([3,3,3,3,2,2],-9438)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65534,node63780x65534,node43300x65534,by simp⟩

theorem node64144x65534 : directEndpoint [5,3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-71500 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x65534 : directEndpoint [5,3,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-28028 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x262138 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (80080 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-19448),([5,3,2,2,1,1,1,1],-71500),([5,3,2,2,2,2],-28028)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65534,node64144x65534,node43664x65534,by simp⟩

theorem node64656x65534 : directEndpoint [5,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-42042 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58512x65534 : directEndpoint [5,3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-27456 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node255120x262138 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (42900 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],-14014),([5,3,2,2,1,1,1,1],-71500),([5,3,3,1,1,1,1,1],-42042),([5,3,3,3,1,1],-27456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x65534,node64144x65534,node64656x65534,node58512x65534,by simp⟩

theorem node42128x65534 : directEndpoint [5,3,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-14014 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node173200x262138 : directEndpoint [5,3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (32032 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],-9438),([5,3,2,2,2,2],-28028),([5,3,3,3,1,1],-27456),([5,3,3,3,2],-14014)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x65534,node43664x65534,node58512x65534,node42128x65534,by simp⟩

theorem node959632x1048554 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-112112 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],42900),([5,3,2,2,2,2,1,1],80080),([5,3,3,3,1,1,1,1],42900),([5,3,3,3,2,2],32032)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262138,node240272x262138,node255120x262138,node173200x262138,by simp⟩

theorem node60072x65534 : directEndpoint [4,2,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-19656 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64136x65534 : directEndpoint [4,4,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-48048 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43656x65534 : directEndpoint [4,4,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20020 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240264x262138 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (67860 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-19448),([4,2,2,2,2,2,1,1],-19656),([4,4,2,2,1,1,1,1],-48048),([4,4,2,2,2,2],-20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65534,node60072x65534,node64136x65534,node43656x65534,by simp⟩

theorem node65040x65534 : directEndpoint [5,5,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7644 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x65534 : directEndpoint [5,5,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-8008 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node256528x262138 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7800 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],-48048),([5,3,2,2,1,1,1,1],-71500),([5,5,1,1,1,1,1,1],-7644),([5,5,2,2,1,1],-8008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65534,node64144x65534,node65040x65534,node59920x65534,by simp⟩

theorem node43536x65534 : directEndpoint [5,5,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174608x262138 : directEndpoint [5,5,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],-20020),([5,3,2,2,2,2],-28028),([5,5,2,2,1,1],-8008),([5,5,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65534,node43664x65534,node59920x65534,node43536x65534,by simp⟩

theorem node961040x1048554 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],67860),([5,3,2,2,2,2,1,1],80080),([5,5,2,2,1,1,1,1],-7800),([5,5,2,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x262138,node240272x262138,node256528x262138,node174608x262138,by simp⟩

theorem node7676432x8388436 : directEndpoint [5,5,4,3,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (92092 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-112112),([5,5,2,2,2,2,1,1],20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048554,node961040x1048554,by simp⟩

theorem node64160x65534 : directEndpoint [6,2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-23100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x65534 : directEndpoint [6,2,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7644 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240288x262138 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11088 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-19656),([6,2,2,2,1,1,1,1],-23100),([6,2,2,2,2,2],-7644)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65534,node64160x65534,node43680x65534,by simp⟩

theorem node65152x65534 : directEndpoint [8,2,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x65534 : directEndpoint [8,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12936 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node256640x262138 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-36036 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],-23100),([8,2,1,1,1,1,1,1],0),([8,2,2,2,1,1],12936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x65534,node65152x65534,node60032x65534,by simp⟩

theorem node43648x65534 : directEndpoint [8,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7644 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174720x262138 : directEndpoint [8,2,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12936 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],-7644),([8,2,2,2,1,1],12936),([8,2,2,2,2],7644)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x65534,node60032x65534,node43648x65534,by simp⟩

theorem node961152x1048554 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (60060 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],11088),([8,2,2,2,1,1,1,1],-36036),([8,2,2,2,2,2],-12936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x262138,node256640x262138,node174720x262138,by simp⟩

theorem node7677056x8388436 : directEndpoint [8,3,3,3,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-52052 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-112112),([8,2,2,2,2,2,1,1],60060)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048554,node961152x1048554,by simp⟩

theorem node65056x65534 : directEndpoint [6,4,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12936 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x65534 : directEndpoint [6,6,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7644 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node260128x262138 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12936 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-7644),([6,4,1,1,1,1,1,1],-12936),([6,6,1,1,1,1],7644)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65534,node65056x65534,node63520x65534,by simp⟩

theorem node63616x65534 : directEndpoint [8,4,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (23100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node260224x262138 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-36036 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],-12936),([8,2,1,1,1,1,1,1],0),([8,4,1,1,1,1],23100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x65534,node65152x65534,node63616x65534,by simp⟩

theorem node254080x262138 : directEndpoint [8,6,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11088 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1048554 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-60060 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],-12936),([8,4,1,1,1,1,1,1],-36036),([8,6,1,1,1,1],11088)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x262138,node260224x262138,node254080x262138,by simp⟩

theorem node231456x262138 : directEndpoint [6,6,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (32032 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x65534 : directEndpoint [6,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27456 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65534 : directEndpoint [8,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (42042 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59520x65534 : directEndpoint [8,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (71500 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node34944x65534 : directEndpoint [8,4,4] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (14014 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231552x262138 : directEndpoint [8,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (42900 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],27456),([8,3,3,1,1],42042),([8,4,2,1,1],71500),([8,4,4],14014)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x65534,node58496x65534,node59520x65534,node34944x65534,by simp⟩

theorem node237696x262138 : directEndpoint [8,6,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (80080 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x262138 : directEndpoint [8,6,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (42900 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1048554 : directEndpoint [8,6,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (112112 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],32032),([8,4,4,1,1],42900),([8,6,2,1,1],80080),([8,6,4],42900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x262138,node231552x262138,node237696x262138,node139392x262138,by simp⟩

theorem node8265856x8388436 : directEndpoint [8,6,4,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (52052 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-60060),([8,6,4,1,1],112112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1048554,node925824x1048554,by simp⟩

theorem node43552x65534 : directEndpoint [6,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (8008 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59424x65534 : directEndpoint [6,6,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (28028 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43040x65534 : directEndpoint [6,6,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174112x262138 : directEndpoint [6,6,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],0),([6,4,2,2,2],8008),([6,6,2,1,1],28028),([6,6,2,2],20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65534,node43552x65534,node59424x65534,node43040x65534,by simp⟩

theorem node43136x65534 : directEndpoint [8,4,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (48048 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174208x262138 : directEndpoint [8,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7800 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],8008),([8,2,2,2,2],7644),([8,4,2,1,1],71500),([8,4,2,2],48048)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x65534,node43648x65534,node59520x65534,node43136x65534,by simp⟩

theorem node172160x262138 : directEndpoint [8,6,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (67860 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1048554 : directEndpoint [8,6,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20020 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],0),([8,4,2,2,2],-7800),([8,6,2,1,1],80080),([8,6,2,2],67860)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x262138,node174208x262138,node237696x262138,node172160x262138,by simp⟩

theorem node5382272x8388436 : directEndpoint [8,6,4,3,2] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-92092 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],-20020),([8,6,4,1,1],112112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1048554,node925824x1048554,by simp⟩

theorem node122822784x134214984 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-80080 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],92092),([8,3,3,3,2,2,1,1],-52052),([8,6,4,1,1,1,1,1],52052),([8,6,4,3,2],-92092)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8388436,node7677056x8388436,node8265856x8388436,node5382272x8388436,by simp⟩

theorem pass134214984 : sourceCheck [4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134214984]
  decide +kernel

theorem node4052x4094 : directEndpoint [3,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-351 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3876x4094 : directEndpoint [3,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-300 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16378 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (427 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-351),([3,3,1,1,1,1,1,1],-224),([3,3,3,1,1,1],-300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4094,node4068x4094,node3876x4094,by simp⟩

theorem node14628x16378 : directEndpoint [3,3,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (309 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x65514 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-798 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],916),([3,3,3,1,1,1,1,1],427),([3,3,3,3,1,1],309)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16378,node16164x16378,node14628x16378,by simp⟩

theorem node10532x16378 : directEndpoint [3,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43300x65514 : directEndpoint [3,3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-486 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],375),([3,3,3,3,1,1],309),([3,3,3,3,2],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16378,node14628x16378,node10532x16378,by simp⟩

theorem node239908x262058 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2748 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-1464),([3,3,3,3,1,1,1,1],-798),([3,3,3,3,2,2],-486)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65514,node63780x65514,node43300x65514,by simp⟩

theorem node3920x4094 : directEndpoint [5,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-336 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16378 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-351),([5,1,1,1,1,1,1,1],-90),([5,2,2,1,1,1],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4094,node4080x4094,node3920x4094,by simp⟩

theorem node3216x4094 : directEndpoint [5,3,3,1] [2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x16378 : directEndpoint [5,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1],-300),([5,2,2,1,1,1],-336),([5,3,1,1,1,1],-216),([5,3,3,1],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3876x4094,node3920x4094,node3984x4094,node3216x4094,by simp⟩

theorem node64656x65514 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (686 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],427),([5,2,2,1,1,1,1,1],75),([5,3,1,1,1,1,1,1],-98),([5,3,3,1,1,1],-432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16378,node16208x16378,node16272x16378,node15504x16378,by simp⟩

theorem node9360x16378 : directEndpoint [5,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58512x65514 : directEndpoint [5,3,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (288 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],309),([5,3,2,2,1,1],-486),([5,3,3,1,1,1],-432),([5,3,3,3],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x16378,node14992x16378,node15504x16378,node9360x16378,by simp⟩

theorem node255120x262058 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1900 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],-798),([5,3,2,2,1,1,1,1],1500),([5,3,3,1,1,1,1,1],686),([5,3,3,3,1,1],288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x65514,node64144x65514,node64656x65514,node58512x65514,by simp⟩

theorem node42128x65514 : directEndpoint [5,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],198),([5,3,2,2,2],-105),([5,3,3,3],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16378,node10896x16378,node9360x16378,by simp⟩

theorem node173200x262058 : directEndpoint [5,3,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1152 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],-486),([5,3,2,2,2,2],756),([5,3,3,3,1,1],288),([5,3,3,3,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x65514,node43664x65514,node58512x65514,node42128x65514,by simp⟩

theorem node959632x1048234 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (9520 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],2748),([5,3,2,2,2,2,1,1],-3720),([5,3,3,3,1,1,1,1],-1900),([5,3,3,3,2,2],-1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262058,node240272x262058,node255120x262058,node173200x262058,by simp⟩

theorem node4072x4094 : directEndpoint [4,2,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-315 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3752x4094 : directEndpoint [4,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16040x16378 : directEndpoint [4,2,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (750 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],-125),([4,2,1,1,1,1,1,1],-315),([4,2,2,2,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4094,node4072x4094,node3752x4094,by simp⟩

theorem node10920x16378 : directEndpoint [4,2,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (287 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x65514 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-864 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],173),([4,2,2,2,1,1,1,1],750),([4,2,2,2,2,2],287)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16378,node16040x16378,node10920x16378,by simp⟩

theorem node3976x4094 : directEndpoint [4,4,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-175 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16264x16378 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-224),([4,2,1,1,1,1,1,1],-315),([4,4,1,1,1,1],-175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4094,node4072x4094,node3976x4094,by simp⟩

theorem node2696x4094 : directEndpoint [4,4,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x16378 : directEndpoint [4,4,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (182 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1],-567),([4,2,2,2,1,1],-560),([4,4,1,1,1,1],-175),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3748x4094,node3752x4094,node3976x4094,node2696x4094,by simp⟩

theorem node64136x65514 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],916),([4,2,2,2,1,1,1,1],750),([4,4,1,1,1,1,1,1],84),([4,4,2,2,1,1],182)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16378,node16040x16378,node16264x16378,node14984x16378,by simp⟩

theorem node2724x4094 : directEndpoint [3,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2728x4094 : directEndpoint [4,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (-225 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3720x4094 : directEndpoint [4,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-135 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10888x16378 : directEndpoint [4,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-240),([4,2,2,2,2],-225),([4,4,2,1,1],-135),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4094,node2728x4094,node3720x4094,node2696x4094,by simp⟩

theorem node43656x65514 : directEndpoint [4,4,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],375),([4,2,2,2,2,2],287),([4,4,2,2,1,1],182),([4,4,2,2,2],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16378,node10920x16378,node14984x16378,node10888x16378,by simp⟩

theorem node240264x262058 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-1464),([4,2,2,2,2,2,1,1],-864),([4,4,2,2,1,1,1,1],-432),([4,4,2,2,2,2],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65514,node60072x65514,node64136x65514,node43656x65514,by simp⟩

theorem node15888x16378 : directEndpoint [5,5,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-266 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65514 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],84),([5,3,1,1,1,1,1,1],-98),([5,5,1,1,1,1],-266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16378,node16272x16378,node15888x16378,by simp⟩

theorem node10768x16378 : directEndpoint [5,5,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (150 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x65514 : directEndpoint [5,5,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-552 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],182),([5,3,2,2,1,1],-486),([5,5,1,1,1,1],-266),([5,5,2,2],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16378,node14992x16378,node15888x16378,node10768x16378,by simp⟩

theorem node256528x262058 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2400 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],-432),([5,3,2,2,1,1,1,1],1500),([5,5,1,1,1,1,1,1],84),([5,5,2,2,1,1],-552)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65514,node64144x65514,node65040x65514,node59920x65514,by simp⟩

theorem node43536x65514 : directEndpoint [5,5,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],150),([5,3,2,2,2],-105),([5,5,2,1,1],-105),([5,5,2,2],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16378,node10896x16378,node14864x16378,node10768x16378,by simp⟩

theorem node174608x262058 : directEndpoint [5,5,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1428 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],-120),([5,3,2,2,2,2],756),([5,5,2,2,1,1],-552),([5,5,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65514,node43664x65514,node59920x65514,node43536x65514,by simp⟩

theorem node961040x1048234 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-8700 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],1152),([5,3,2,2,2,2,1,1],-3720),([5,5,2,2,1,1,1,1],2400),([5,5,2,2,2,2],1428)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x262058,node240272x262058,node256528x262058,node174608x262058,by simp⟩

theorem node7676432x8385876 : directEndpoint [5,5,4,3,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-820 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],9520),([5,5,2,2,2,2,1,1],-8700)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048234,node961040x1048234,by simp⟩

theorem node16288x16378 : directEndpoint [6,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-315 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x16378 : directEndpoint [6,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-735 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x65514 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1800 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],750),([6,2,1,1,1,1,1,1],-315),([6,2,2,2,1,1],-735)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x16378,node16288x16378,node15008x16378,by simp⟩

theorem node10912x16378 : directEndpoint [6,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (-266 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x65514 : directEndpoint [6,2,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (756 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],287),([6,2,2,2,1,1],-735),([6,2,2,2,2],-266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x16378,node15008x16378,node10912x16378,by simp⟩

theorem node240288x262058 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-3420 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-864),([6,2,2,2,1,1,1,1],1800),([6,2,2,2,2,2],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65514,node64160x65514,node43680x65514,by simp⟩

theorem node16000x16378 : directEndpoint [8,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-315 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x65514 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,2,1,1,1,1,1,1],-315),([8,2,1,1,1,1],-315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16288x16378,node16000x16378,by simp⟩

theorem node10880x16378 : directEndpoint [8,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x65514 : directEndpoint [8,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1],-735),([8,2,1,1,1,1],-315),([8,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15008x16378,node16000x16378,node10880x16378,by simp⟩

theorem node256640x262058 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2304 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],1800),([8,2,1,1,1,1,1,1],0),([8,2,2,2,1,1],-504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x65514,node65152x65514,node60032x65514,by simp⟩

theorem node43648x65514 : directEndpoint [8,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2],-266),([8,2,2,1,1],-98),([8,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10912x16378,node14976x16378,node10880x16378,by simp⟩

theorem node174720x262058 : directEndpoint [8,2,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1176 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],756),([8,2,2,2,1,1],-504),([8,2,2,2,2],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x65514,node60032x65514,node43648x65514,by simp⟩

theorem node961152x1048234 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-6900 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],-3420),([8,2,2,2,1,1,1,1],2304),([8,2,2,2,2,2],1176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x262058,node256640x262058,node174720x262058,by simp⟩

theorem node7677056x8385876 : directEndpoint [8,3,3,3,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2620 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],9520),([8,2,2,2,2,2,1,1],-6900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048234,node961152x1048234,by simp⟩

theorem node15904x16378 : directEndpoint [6,4,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-735 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x65514 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],84),([6,2,1,1,1,1,1,1],-315),([6,4,1,1,1,1],-735)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16378,node16288x16378,node15904x16378,by simp⟩

theorem node14368x16378 : directEndpoint [6,6,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (287 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x65514 : directEndpoint [6,6,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1],-266),([6,4,1,1,1,1],-735),([6,6,1,1],287)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15888x16378,node15904x16378,node14368x16378,by simp⟩

theorem node260128x262058 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1176 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],84),([6,4,1,1,1,1,1,1],504),([6,6,1,1,1,1],-756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65514,node65056x65514,node63520x65514,by simp⟩

theorem node14464x16378 : directEndpoint [8,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (750 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63616x65514 : directEndpoint [8,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1800 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1],-735),([8,2,1,1,1,1],-315),([8,4,1,1],750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15904x16378,node16000x16378,node14464x16378,by simp⟩

theorem node260224x262058 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2304 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],504),([8,2,1,1,1,1,1,1],0),([8,4,1,1,1,1],-1800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x65514,node65152x65514,node63616x65514,by simp⟩

theorem node57472x65514 : directEndpoint [8,6,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (864 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x262058 : directEndpoint [8,6,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-3420 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],-756),([8,4,1,1,1,1],-1800),([8,6,1,1],864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x65514,node63616x65514,node57472x65514,by simp⟩

theorem node1040512x1048234 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (6900 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],1176),([8,4,1,1,1,1,1,1],2304),([8,6,1,1,1,1],-3420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x262058,node260224x262058,node254080x262058,by simp⟩

theorem node14472x16378 : directEndpoint [4,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16378 : directEndpoint [5,5,4] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57872x65514 : directEndpoint [5,5,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],75),([5,5,2,1,1],-105),([5,5,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16378,node14864x16378,node8720x16378,by simp⟩

theorem node14624x16378 : directEndpoint [6,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8736x16378 : directEndpoint [6,4,4] [2,2,1,1,1,1,1,1,1,1,1,1] = (309 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x65514 : directEndpoint [6,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-288 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],75),([6,3,3,1,1],-432),([6,4,2,1,1],-486),([6,4,4],309)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16378,node14624x16378,node14880x16378,node8736x16378,by simp⟩

theorem node34848x65514 : directEndpoint [6,6,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (486 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231456x262058 : directEndpoint [6,6,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1152 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-378),([6,4,4,1,1],-288),([6,6,2,1,1],-756),([6,6,4],486)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65514,node57888x65514,node59424x65514,node34848x65514,by simp⟩

theorem node15488x16378 : directEndpoint [8,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9344x16378 : directEndpoint [8,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (427 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65514 : directEndpoint [8,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-686 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-432),([8,2,2,1,1],-98),([8,3,1,1,1],75),([8,3,3],427)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14624x16378,node14976x16378,node15488x16378,node9344x16378,by simp⟩

theorem node34944x65514 : directEndpoint [8,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (798 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231552x262058 : directEndpoint [8,4,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1900 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],-288),([8,3,3,1,1],-686),([8,4,2,1,1],-1500),([8,4,4],798)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x65514,node58496x65514,node59520x65514,node34944x65514,by simp⟩

theorem node139392x262058 : directEndpoint [8,6,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2748 : ℤ) := by
  refine certified_endpoint [([6,6,4],486),([8,4,4],798),([8,6,2],1464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34848x65514,node34944x65514,node41088x65514,by simp⟩

theorem node925824x1048234 : directEndpoint [8,6,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-9520 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],-1152),([8,4,4,1,1],-1900),([8,6,2,1,1],-3720),([8,6,4],2748)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x262058,node231552x262058,node237696x262058,node139392x262058,by simp⟩

theorem node8265856x8385876 : directEndpoint [8,6,4,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2620 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],6900),([8,6,4,1,1],-9520)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1048234,node925824x1048234,by simp⟩

theorem node10784x16378 : directEndpoint [6,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (182 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x65514 : directEndpoint [6,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (552 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],150),([6,2,2,2,2],-266),([6,4,2,1,1],-486),([6,4,2,2],182)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16378,node10912x16378,node14880x16378,node10784x16378,by simp⟩

theorem node43040x65514 : directEndpoint [6,6,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],150),([6,4,2,2],182),([6,6,1,1],287),([6,6,2],375)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16378,node10784x16378,node14368x16378,node10272x16378,by simp⟩

theorem node174112x262058 : directEndpoint [6,6,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1428 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],0),([6,4,2,2,2],552),([6,6,2,1,1],-756),([6,6,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65514,node43552x65514,node59424x65514,node43040x65514,by simp⟩

theorem node43136x65514 : directEndpoint [8,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],182),([8,2,2,2],84),([8,4,1,1],750),([8,4,2],916)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10784x16378,node10880x16378,node14464x16378,node10368x16378,by simp⟩

theorem node174208x262058 : directEndpoint [8,4,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2400 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],552),([8,2,2,2,2],-84),([8,4,2,1,1],-1500),([8,4,2,2],432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x65514,node43648x65514,node59520x65514,node43136x65514,by simp⟩

theorem node172160x262058 : directEndpoint [8,6,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],120),([8,4,2,2],432),([8,6,1,1],864),([8,6,2],1464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x65514,node43136x65514,node57472x65514,node41088x65514,by simp⟩

theorem node696448x1048234 : directEndpoint [8,6,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (8700 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],1428),([8,4,2,2,2],2400),([8,6,2,1,1],-3720),([8,6,2,2],1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x262058,node174208x262058,node237696x262058,node172160x262058,by simp⟩

theorem node5382272x8385876 : directEndpoint [8,6,4,3,2] [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (820 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],8700),([8,6,4,1,1],-9520)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1048234,node925824x1048234,by simp⟩

theorem node122822784x134174024 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-3600 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-820),([8,3,3,3,2,2,1,1],2620),([8,6,4,1,1,1,1,1],-2620),([8,6,4,3,2],820)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8385876,node7677056x8385876,node8265856x8385876,node5382272x8385876,by simp⟩

theorem pass134174024 : sourceCheck [4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134174024]
  decide +kernel

theorem node4052x4074 : directEndpoint [3,2,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3876x4074 : directEndpoint [3,3,3,1,1,1] [2,2,2,1,1,1,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16298 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (39 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-27),([3,3,1,1,1,1,1,1],-8),([3,3,3,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4074,node4068x4074,node3876x4074,by simp⟩

theorem node14628x16298 : directEndpoint [3,3,3,3,1,1] [2,2,2,2,1,1,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x65194 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],60),([3,3,3,1,1,1,1,1],39),([3,3,3,3,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16298,node16164x16298,node14628x16298,by simp⟩

theorem node10532x16298 : directEndpoint [3,3,3,3,2] [2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43300x65194 : directEndpoint [3,3,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],27),([3,3,3,3,1,1],9),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16298,node14628x16298,node10532x16298,by simp⟩

theorem node239908x260778 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-120),([3,3,3,3,1,1,1,1],-30),([3,3,3,3,2,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65194,node63780x65194,node43300x65194,by simp⟩

theorem node3920x4074 : directEndpoint [5,2,2,1,1,1] [2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16298 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-97 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-27),([5,1,1,1,1,1,1,1],22),([5,2,2,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4074,node4080x4074,node3920x4074,by simp⟩

theorem node3216x4074 : directEndpoint [5,3,3,1] [2,2,2,1,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x16298 : directEndpoint [5,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1],-20),([5,2,2,1,1,1],48),([5,3,1,1,1,1],0),([5,3,3,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3876x4074,node3920x4074,node3984x4074,node3216x4074,by simp⟩

theorem node64656x65194 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (230 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],39),([5,2,2,1,1,1,1,1],-97),([5,3,1,1,1,1,1,1],14),([5,3,3,1,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16298,node16208x16298,node16272x16298,node15504x16298,by simp⟩

theorem node9360x16298 : directEndpoint [5,3,3,3] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58512x65194 : directEndpoint [5,3,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],9),([5,3,2,2,1,1],-54),([5,3,3,1,1,1],-80),([5,3,3,3],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x16298,node14992x16298,node15504x16298,node9360x16298,by simp⟩

theorem node255120x260778 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],-30),([5,3,2,2,1,1,1,1],100),([5,3,3,1,1,1,1,1],230),([5,3,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x65194,node64144x65194,node64656x65194,node58512x65194,by simp⟩

theorem node42128x65194 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],19),([5,3,3,3],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16298,node10896x16298,node9360x16298,by simp⟩

theorem node173200x260778 : directEndpoint [5,3,3,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],-30),([5,3,2,2,2,2],100),([5,3,3,3,1,1],0),([5,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x65194,node43664x65194,node58512x65194,node42128x65194,by simp⟩

theorem node959632x1043114 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],180),([5,3,2,2,2,2,1,1],-320),([5,3,3,3,1,1,1,1],100),([5,3,3,3,2,2],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x260778,node240272x260778,node255120x260778,node173200x260778,by simp⟩

theorem node4072x4074 : directEndpoint [4,2,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3752x4074 : directEndpoint [4,2,2,2,1,1] [2,2,2,1,1,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16040x16298 : directEndpoint [4,2,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],-25),([4,2,1,1,1,1,1,1],21),([4,2,2,2,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4074,node4072x4074,node3752x4074,by simp⟩

theorem node10920x16298 : directEndpoint [4,2,2,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x65194 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],33),([4,2,2,2,1,1,1,1],-70),([4,2,2,2,2,2],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16298,node16040x16298,node10920x16298,by simp⟩

theorem node3976x4074 : directEndpoint [4,4,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16264x16298 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-8),([4,2,1,1,1,1,1,1],21),([4,4,1,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4074,node4072x4074,node3976x4074,by simp⟩

theorem node2696x4074 : directEndpoint [4,4,2,2] [2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x16298 : directEndpoint [4,4,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (66 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1],-27),([4,2,2,2,1,1],24),([4,4,1,1,1,1],-15),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3748x4074,node3752x4074,node3976x4074,node2696x4074,by simp⟩

theorem node64136x65194 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],60),([4,2,2,2,1,1,1,1],-70),([4,4,1,1,1,1,1,1],44),([4,4,2,2,1,1],66)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16298,node16040x16298,node16264x16298,node14984x16298,by simp⟩

theorem node2724x4074 : directEndpoint [3,3,2,2,2] [2,2,2,1,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2728x4074 : directEndpoint [4,2,2,2,2] [2,2,2,1,1,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3720x4074 : directEndpoint [4,4,2,1,1] [2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10888x16298 : directEndpoint [4,4,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-8),([4,2,2,2,2],15),([4,4,2,1,1],-27),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4074,node2728x4074,node3720x4074,node2696x4074,by simp⟩

theorem node43656x65194 : directEndpoint [4,4,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],27),([4,2,2,2,2,2],-17),([4,4,2,2,1,1],66),([4,4,2,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16298,node10920x16298,node14984x16298,node10888x16298,by simp⟩

theorem node240264x260778 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-120),([4,2,2,2,2,2,1,1],120),([4,4,2,2,1,1,1,1],-240),([4,4,2,2,2,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65194,node60072x65194,node64136x65194,node43656x65194,by simp⟩

theorem node15888x16298 : directEndpoint [5,5,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65194 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],44),([5,3,1,1,1,1,1,1],14),([5,5,1,1,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16298,node16272x16298,node15888x16298,by simp⟩

theorem node10768x16298 : directEndpoint [5,5,2,2] [2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x65194 : directEndpoint [5,5,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-200 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],66),([5,3,2,2,1,1],-54),([5,5,1,1,1,1],30),([5,5,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16298,node14992x16298,node15888x16298,node10768x16298,by simp⟩

theorem node256528x260778 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (600 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],-240),([5,3,2,2,1,1,1,1],100),([5,5,1,1,1,1,1,1],-60),([5,5,2,2,1,1],-200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65194,node64144x65194,node65040x65194,node59920x65194,by simp⟩

theorem node43536x65194 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],50),([5,3,2,2,2],19),([5,5,2,1,1],19),([5,5,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16298,node10896x16298,node14864x16298,node10768x16298,by simp⟩

theorem node174608x260778 : directEndpoint [5,5,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],-60),([5,3,2,2,2,2],100),([5,5,2,2,1,1],-200),([5,5,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65194,node43664x65194,node59920x65194,node43536x65194,by simp⟩

theorem node961040x1043114 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1820 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],540),([5,3,2,2,2,2,1,1],-320),([5,5,2,2,1,1,1,1],600),([5,5,2,2,2,2],360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x260778,node240272x260778,node256528x260778,node174608x260778,by simp⟩

theorem node7676432x8344916 : directEndpoint [5,5,4,3,2,2,1,1] [3,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],560),([5,5,2,2,2,2,1,1],-1820)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1043114,node961040x1043114,by simp⟩

theorem node16288x16298 : directEndpoint [6,2,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x16298 : directEndpoint [6,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x65194 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],-70),([6,2,1,1,1,1,1,1],21),([6,2,2,2,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x16298,node16288x16298,node15008x16298,by simp⟩

theorem node10912x16298 : directEndpoint [6,2,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x65194 : directEndpoint [6,2,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],-17),([6,2,2,2,1,1],9),([6,2,2,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x16298,node15008x16298,node10912x16298,by simp⟩

theorem node240288x260778 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],120),([6,2,2,2,1,1,1,1],-100),([6,2,2,2,2,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65194,node64160x65194,node43680x65194,by simp⟩

theorem node16000x16298 : directEndpoint [8,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x65194 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,2,1,1,1,1,1,1],21),([8,2,1,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16288x16298,node16000x16298,by simp⟩

theorem node10880x16298 : directEndpoint [8,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (44 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x65194 : directEndpoint [8,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1],9),([8,2,1,1,1,1],21),([8,2,2,2],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15008x16298,node16000x16298,node10880x16298,by simp⟩

theorem node256640x260778 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],-100),([8,2,1,1,1,1,1,1],0),([8,2,2,2,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x65194,node65152x65194,node60032x65194,by simp⟩

theorem node43648x65194 : directEndpoint [8,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2],30),([8,2,2,1,1],14),([8,2,2,2],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10912x16298,node14976x16298,node10880x16298,by simp⟩

theorem node174720x260778 : directEndpoint [8,2,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],4),([8,2,2,2,1,1],-56),([8,2,2,2,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x65194,node60032x65194,node43648x65194,by simp⟩

theorem node961152x1043114 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],216),([8,2,2,2,1,1,1,1],-44),([8,2,2,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x260778,node256640x260778,node174720x260778,by simp⟩

theorem node7677056x8344916 : directEndpoint [8,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,2,1,1,1,1,1,1] = (700 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],560),([8,2,2,2,2,2,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1043114,node961152x1043114,by simp⟩

theorem node15904x16298 : directEndpoint [6,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x65194 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],44),([6,2,1,1,1,1,1,1],21),([6,4,1,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16298,node16288x16298,node15904x16298,by simp⟩

theorem node14368x16298 : directEndpoint [6,6,1,1] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x65194 : directEndpoint [6,6,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1],30),([6,4,1,1,1,1],9),([6,6,1,1],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15888x16298,node15904x16298,node14368x16298,by simp⟩

theorem node260128x260778 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-60),([6,4,1,1,1,1,1,1],56),([6,6,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65194,node65056x65194,node63520x65194,by simp⟩

theorem node14464x16298 : directEndpoint [8,4,1,1] [2,2,2,2,1,1,1,1,1,1] = (-70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63616x65194 : directEndpoint [8,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1],9),([8,2,1,1,1,1],21),([8,4,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15904x16298,node16000x16298,node14464x16298,by simp⟩

theorem node260224x260778 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],56),([8,2,1,1,1,1,1,1],0),([8,4,1,1,1,1],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x65194,node65152x65194,node63616x65194,by simp⟩

theorem node57472x65194 : directEndpoint [8,6,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x260778 : directEndpoint [8,6,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],-4),([8,4,1,1,1,1],100),([8,6,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x65194,node63616x65194,node57472x65194,by simp⟩

theorem node1040512x1043114 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],120),([8,4,1,1,1,1,1,1],-44),([8,6,1,1,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x260778,node260224x260778,node254080x260778,by simp⟩

theorem node14472x16298 : directEndpoint [4,4,4,1,1] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16298 : directEndpoint [5,5,4] [2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57872x65194 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-17),([5,5,2,1,1],19),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16298,node14864x16298,node8720x16298,by simp⟩

theorem node14624x16298 : directEndpoint [6,3,3,1,1] [2,2,2,2,1,1,1,1,1,1] = (-80 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8736x16298 : directEndpoint [6,4,4] [2,2,2,2,1,1,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x65194 : directEndpoint [6,4,4,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-17),([6,3,3,1,1],-80),([6,4,2,1,1],-54),([6,4,4],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16298,node14624x16298,node14880x16298,node8736x16298,by simp⟩

theorem node34848x65194 : directEndpoint [6,6,4] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231456x260778 : directEndpoint [6,6,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],30),([6,4,4,1,1],0),([6,6,2,1,1],-100),([6,6,4],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65194,node57888x65194,node59424x65194,node34848x65194,by simp⟩

theorem node15488x16298 : directEndpoint [8,3,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-97 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9344x16298 : directEndpoint [8,3,3] [2,2,2,2,1,1,1,1,1,1] = (39 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65194 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-230 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-80),([8,2,2,1,1],14),([8,3,1,1,1],-97),([8,3,3],39)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14624x16298,node14976x16298,node15488x16298,node9344x16298,by simp⟩

theorem node34944x65194 : directEndpoint [8,4,4] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231552x260778 : directEndpoint [8,4,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],0),([8,3,3,1,1],-230),([8,4,2,1,1],-100),([8,4,4],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x65194,node58496x65194,node59520x65194,node34944x65194,by simp⟩

theorem node139392x260778 : directEndpoint [8,6,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([6,6,4],30),([8,4,4],30),([8,6,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34848x65194,node34944x65194,node41088x65194,by simp⟩

theorem node925824x1043114 : directEndpoint [8,6,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],-160),([8,4,4,1,1],100),([8,6,2,1,1],-320),([8,6,4],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x260778,node231552x260778,node237696x260778,node139392x260778,by simp⟩

theorem node8265856x8344916 : directEndpoint [8,6,4,1,1,1,1,1] [3,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-700 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-140),([8,6,4,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1043114,node925824x1043114,by simp⟩

theorem node10784x16298 : directEndpoint [6,4,2,2] [2,2,2,2,1,1,1,1,1,1] = (66 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x65194 : directEndpoint [6,4,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],50),([6,2,2,2,2],30),([6,4,2,1,1],-54),([6,4,2,2],66)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16298,node10912x16298,node14880x16298,node10784x16298,by simp⟩

theorem node43040x65194 : directEndpoint [6,6,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],50),([6,4,2,2],66),([6,6,1,1],-17),([6,6,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16298,node10784x16298,node14368x16298,node10272x16298,by simp⟩

theorem node174112x260778 : directEndpoint [6,6,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],0),([6,4,2,2,2],200),([6,6,2,1,1],-100),([6,6,2,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65194,node43552x65194,node59424x65194,node43040x65194,by simp⟩

theorem node43136x65194 : directEndpoint [8,4,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],66),([8,2,2,2],44),([8,4,1,1],-70),([8,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10784x16298,node10880x16298,node14464x16298,node10368x16298,by simp⟩

theorem node174208x260778 : directEndpoint [8,4,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (600 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],200),([8,2,2,2,2],60),([8,4,2,1,1],-100),([8,4,2,2],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x65194,node43648x65194,node59520x65194,node43136x65194,by simp⟩

theorem node172160x260778 : directEndpoint [8,6,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],60),([8,4,2,2],240),([8,6,1,1],-120),([8,6,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x65194,node43136x65194,node57472x65194,node41088x65194,by simp⟩

theorem node696448x1043114 : directEndpoint [8,6,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (1820 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],360),([8,4,2,2,2],600),([8,6,2,1,1],-320),([8,6,2,2],540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x260778,node174208x260778,node237696x260778,node172160x260778,by simp⟩

theorem node5382272x8344916 : directEndpoint [8,6,4,3,2] [3,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],1820),([8,6,4,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1043114,node925824x1043114,by simp⟩

theorem node122822784x133518664 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-3920 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],1260),([8,3,3,3,2,2,1,1],700),([8,6,4,1,1,1,1,1],-700),([8,6,4,3,2],-1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8344916,node7677056x8344916,node8265856x8344916,node5382272x8344916,by simp⟩

theorem pass133518664 : sourceCheck [4,3,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133518664]
  decide +kernel

theorem node4052x3754 : directEndpoint [3,2,2,1,1,1,1,1] [2,2,2,2,2,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3876x3754 : directEndpoint [3,3,3,1,1,1] [2,2,2,2,2,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x15018 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],9),([3,3,1,1,1,1,1,1],-16),([3,3,3,1,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x3754,node4068x3754,node3876x3754,by simp⟩

theorem node14628x15018 : directEndpoint [3,3,3,3,1,1] [2,2,2,2,2,2,1,1] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63780x60074 : directEndpoint [3,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],36),([3,3,3,1,1,1,1,1],-45),([3,3,3,3,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x15018,node16164x15018,node14628x15018,by simp⟩

theorem node10532x15018 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43300x60074 : directEndpoint [3,3,3,3,2,2] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],15),([3,3,3,3,1,1],45),([3,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x15018,node14628x15018,node10532x15018,by simp⟩

theorem node239908x240298 : directEndpoint [3,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-56),([3,3,3,3,1,1,1,1],-126),([3,3,3,3,2,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x60074,node63780x60074,node43300x60074,by simp⟩

theorem node3920x3754 : directEndpoint [5,2,2,1,1,1] [2,2,2,2,2,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x15018 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],9),([5,1,1,1,1,1,1,1],-10),([5,2,2,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x3754,node4080x3754,node3920x3754,by simp⟩

theorem node3216x3754 : directEndpoint [5,3,3,1] [2,2,2,2,2,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x15018 : directEndpoint [5,3,3,1,1,1] [2,2,2,2,2,2,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1],20),([5,2,2,1,1,1],-16),([5,3,1,1,1,1],24),([5,3,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3876x3754,node3920x3754,node3984x3754,node3216x3754,by simp⟩

theorem node64656x60074 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-45),([5,2,2,1,1,1,1,1],35),([5,3,1,1,1,1,1,1],-50),([5,3,3,1,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x15018,node16208x15018,node16272x15018,node15504x15018,by simp⟩

theorem node9360x15018 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58512x60074 : directEndpoint [5,3,3,3,1,1] [2,2,2,2,2,2,2,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],45),([5,3,2,2,1,1],-54),([5,3,3,1,1,1],80),([5,3,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x15018,node14992x15018,node15504x15018,node9360x15018,by simp⟩

theorem node255120x240298 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-700 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],-126),([5,3,2,2,1,1,1,1],140),([5,3,3,1,1,1,1,1],-210),([5,3,3,3,1,1],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x60074,node64144x60074,node64656x60074,node58512x60074,by simp⟩

theorem node42128x60074 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],15),([5,3,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x15018,node10896x15018,node9360x15018,by simp⟩

theorem node173200x240298 : directEndpoint [5,3,3,3,2,2] [2,2,2,2,2,2,2,2,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],-70),([5,3,2,2,2,2],84),([5,3,3,3,1,1],224),([5,3,3,3,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x60074,node43664x60074,node58512x60074,node42128x60074,by simp⟩

theorem node959632x961194 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],252),([5,3,2,2,2,2,1,1],-280),([5,3,3,3,1,1,1,1],-700),([5,3,3,3,2,2],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x240298,node240272x240298,node255120x240298,node173200x240298,by simp⟩

theorem node4072x3754 : directEndpoint [4,2,1,1,1,1,1,1] [2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3752x3754 : directEndpoint [4,2,2,2,1,1] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16040x15018 : directEndpoint [4,2,2,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],-5),([4,2,1,1,1,1,1,1],5),([4,2,2,2,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x3754,node4072x3754,node3752x3754,by simp⟩

theorem node10920x15018 : directEndpoint [4,2,2,2,2,2] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x60074 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([4,2,2,2,1,1,1,1],-10),([4,2,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15018,node16040x15018,node10920x15018,by simp⟩

theorem node3976x3754 : directEndpoint [4,4,1,1,1,1] [2,2,2,2,2,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16264x15018 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-16),([4,2,1,1,1,1,1,1],5),([4,4,1,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x3754,node4072x3754,node3976x3754,by simp⟩

theorem node2696x3754 : directEndpoint [4,4,2,2] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x15018 : directEndpoint [4,4,2,2,1,1] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1],-15),([4,2,2,2,1,1],0),([4,4,1,1,1,1],-15),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3748x3754,node3752x3754,node3976x3754,node2696x3754,by simp⟩

theorem node64136x60074 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],36),([4,2,2,2,1,1,1,1],-10),([4,4,1,1,1,1,1,1],36),([4,4,2,2,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x15018,node16040x15018,node16264x15018,node14984x15018,by simp⟩

theorem node2724x3754 : directEndpoint [3,3,2,2,2] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2728x3754 : directEndpoint [4,2,2,2,2] [2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3720x3754 : directEndpoint [4,4,2,1,1] [2,2,2,2,2,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10888x15018 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],0),([4,2,2,2,2],15),([4,4,2,1,1],-15),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x3754,node2728x3754,node3720x3754,node2696x3754,by simp⟩

theorem node43656x60074 : directEndpoint [4,4,2,2,2,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],15),([4,2,2,2,2,2],15),([4,4,2,2,1,1],30),([4,4,2,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x15018,node10920x15018,node14984x15018,node10888x15018,by simp⟩

theorem node240264x240298 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-56),([4,2,2,2,2,2,1,1],0),([4,4,2,2,1,1,1,1],-112),([4,4,2,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x60074,node60072x60074,node64136x60074,node43656x60074,by simp⟩

theorem node15888x15018 : directEndpoint [5,5,1,1,1,1] [2,2,2,2,2,2,1,1] = (54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x60074 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],36),([5,3,1,1,1,1,1,1],-50),([5,5,1,1,1,1],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x15018,node16272x15018,node15888x15018,by simp⟩

theorem node10768x15018 : directEndpoint [5,5,2,2] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x60074 : directEndpoint [5,5,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],30),([5,3,2,2,1,1],-54),([5,5,1,1,1,1],54),([5,5,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x15018,node14992x15018,node15888x15018,node10768x15018,by simp⟩

theorem node256528x240298 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],-112),([5,3,2,2,1,1,1,1],140),([5,5,1,1,1,1,1,1],-140),([5,5,2,2,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x60074,node64144x60074,node65040x60074,node59920x60074,by simp⟩

theorem node43536x60074 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],30),([5,3,2,2,2],15),([5,5,2,1,1],15),([5,5,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x15018,node10896x15018,node14864x15018,node10768x15018,by simp⟩

theorem node174608x240298 : directEndpoint [5,5,2,2,2,2] [2,2,2,2,2,2,2,2,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],0),([5,3,2,2,2,2],84),([5,5,2,2,1,1],-168),([5,5,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x60074,node43664x60074,node59920x60074,node43536x60074,by simp⟩

theorem node961040x961194 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],168),([5,3,2,2,2,2,1,1],-280),([5,5,2,2,1,1,1,1],560),([5,5,2,2,2,2],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x240298,node240272x240298,node256528x240298,node174608x240298,by simp⟩

theorem node7676432x7689556 : directEndpoint [5,5,4,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,2,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1680),([5,5,2,2,2,2,1,1],-1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x961194,node961040x961194,by simp⟩

theorem node16288x15018 : directEndpoint [6,2,1,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x15018 : directEndpoint [6,2,2,2,1,1] [2,2,2,2,2,2,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x60074 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],-10),([6,2,1,1,1,1,1,1],5),([6,2,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x15018,node16288x15018,node15008x15018,by simp⟩

theorem node10912x15018 : directEndpoint [6,2,2,2,2] [2,2,2,2,2,2,1,1] = (54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x60074 : directEndpoint [6,2,2,2,2,2] [2,2,2,2,2,2,2,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],15),([6,2,2,2,1,1],-15),([6,2,2,2,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x15018,node15008x15018,node10912x15018,by simp⟩

theorem node240288x240298 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],0),([6,2,2,2,1,1,1,1],0),([6,2,2,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x60074,node64160x60074,node43680x60074,by simp⟩

theorem node16000x15018 : directEndpoint [8,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x60074 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,2,1,1,1,1,1,1],5),([8,2,1,1,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16288x15018,node16000x15018,by simp⟩

theorem node10880x15018 : directEndpoint [8,2,2,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x60074 : directEndpoint [8,2,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1],-15),([8,2,1,1,1,1],5),([8,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15008x15018,node16000x15018,node10880x15018,by simp⟩

theorem node256640x240298 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],0),([8,2,1,1,1,1,1,1],0),([8,2,2,2,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x60074,node65152x60074,node60032x60074,by simp⟩

theorem node43648x60074 : directEndpoint [8,2,2,2,2] [2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2],54),([8,2,2,1,1],-50),([8,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10912x15018,node14976x15018,node10880x15018,by simp⟩

theorem node174720x240298 : directEndpoint [8,2,2,2,2,2] [2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],84),([8,2,2,2,1,1],-56),([8,2,2,2,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x60074,node60032x60074,node43648x60074,by simp⟩

theorem node961152x961194 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],-84),([8,2,2,2,1,1,1,1],56),([8,2,2,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x240298,node256640x240298,node174720x240298,by simp⟩

theorem node7677056x7689556 : directEndpoint [8,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,2,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1680),([8,2,2,2,2,2,1,1],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x961194,node961152x961194,by simp⟩

theorem node15904x15018 : directEndpoint [6,4,1,1,1,1] [2,2,2,2,2,2,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x60074 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],36),([6,2,1,1,1,1,1,1],5),([6,4,1,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x15018,node16288x15018,node15904x15018,by simp⟩

theorem node14368x15018 : directEndpoint [6,6,1,1] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x60074 : directEndpoint [6,6,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1],54),([6,4,1,1,1,1],-15),([6,6,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15888x15018,node15904x15018,node14368x15018,by simp⟩

theorem node260128x240298 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-140),([6,4,1,1,1,1,1,1],56),([6,6,1,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x60074,node65056x60074,node63520x60074,by simp⟩

theorem node14464x15018 : directEndpoint [8,4,1,1] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63616x60074 : directEndpoint [8,4,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1],-15),([8,2,1,1,1,1],5),([8,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15904x15018,node16000x15018,node14464x15018,by simp⟩

theorem node260224x240298 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],56),([8,2,1,1,1,1,1,1],0),([8,4,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x60074,node65152x60074,node63616x60074,by simp⟩

theorem node57472x60074 : directEndpoint [8,6,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x240298 : directEndpoint [8,6,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],-84),([8,4,1,1,1,1],0),([8,6,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x60074,node63616x60074,node57472x60074,by simp⟩

theorem node1040512x961194 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],280),([8,4,1,1,1,1,1,1],56),([8,6,1,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x240298,node260224x240298,node254080x240298,by simp⟩

theorem node14472x15018 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x15018 : directEndpoint [5,5,4] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57872x60074 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-45),([5,5,2,1,1],15),([5,5,4],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x15018,node14864x15018,node8720x15018,by simp⟩

theorem node14624x15018 : directEndpoint [6,3,3,1,1] [2,2,2,2,2,2,1,1] = (80 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8736x15018 : directEndpoint [6,4,4] [2,2,2,2,2,2,1,1] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x60074 : directEndpoint [6,4,4,1,1] [2,2,2,2,2,2,2,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-45),([6,3,3,1,1],80),([6,4,2,1,1],-54),([6,4,4],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x15018,node14624x15018,node14880x15018,node8736x15018,by simp⟩

theorem node34848x60074 : directEndpoint [6,6,4] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231456x240298 : directEndpoint [6,6,4,1,1] [2,2,2,2,2,2,2,2,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],70),([6,4,4,1,1],-224),([6,6,2,1,1],-84),([6,6,4],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x60074,node57888x60074,node59424x60074,node34848x60074,by simp⟩

theorem node15488x15018 : directEndpoint [8,3,1,1,1] [2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9344x15018 : directEndpoint [8,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x60074 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,2,2,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],80),([8,2,2,1,1],-50),([8,3,1,1,1],35),([8,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14624x15018,node14976x15018,node15488x15018,node9344x15018,by simp⟩

theorem node34944x60074 : directEndpoint [8,4,4] [2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231552x240298 : directEndpoint [8,4,4,1,1] [2,2,2,2,2,2,2,2,1,1] = (-700 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],-224),([8,3,3,1,1],210),([8,4,2,1,1],-140),([8,4,4],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x60074,node58496x60074,node59520x60074,node34944x60074,by simp⟩

theorem node139392x240298 : directEndpoint [8,6,4] [2,2,2,2,2,2,2,2,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([6,6,4],70),([8,4,4],126),([8,6,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34848x60074,node34944x60074,node41088x60074,by simp⟩

theorem node925824x961194 : directEndpoint [8,6,4,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],-448),([8,4,4,1,1],-700),([8,6,2,1,1],-280),([8,6,4],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x240298,node231552x240298,node237696x240298,node139392x240298,by simp⟩

theorem node8265856x7689556 : directEndpoint [8,6,4,1,1,1,1,1] [3,2,2,2,2,2,2,2,2,2,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],420),([8,6,4,1,1],-1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x961194,node925824x961194,by simp⟩

theorem node10784x15018 : directEndpoint [6,4,2,2] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x60074 : directEndpoint [6,4,2,2,2] [2,2,2,2,2,2,2,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],30),([6,2,2,2,2],54),([6,4,2,1,1],-54),([6,4,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x15018,node10912x15018,node14880x15018,node10784x15018,by simp⟩

theorem node43040x60074 : directEndpoint [6,6,2,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],30),([6,4,2,2],30),([6,6,1,1],15),([6,6,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x15018,node10784x15018,node14368x15018,node10272x15018,by simp⟩

theorem node174112x240298 : directEndpoint [6,6,2,2,2] [2,2,2,2,2,2,2,2,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],0),([6,4,2,2,2],168),([6,6,2,1,1],-84),([6,6,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x60074,node43552x60074,node59424x60074,node43040x60074,by simp⟩

theorem node43136x60074 : directEndpoint [8,4,2,2] [2,2,2,2,2,2,2,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],30),([8,2,2,2],36),([8,4,1,1],-10),([8,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10784x15018,node10880x15018,node14464x15018,node10368x15018,by simp⟩

theorem node174208x240298 : directEndpoint [8,4,2,2,2] [2,2,2,2,2,2,2,2,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],168),([8,2,2,2,2],140),([8,4,2,1,1],-140),([8,4,2,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x60074,node43648x60074,node59520x60074,node43136x60074,by simp⟩

theorem node172160x240298 : directEndpoint [8,6,2,2] [2,2,2,2,2,2,2,2,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],0),([8,4,2,2],112),([8,6,1,1],0),([8,6,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x60074,node43136x60074,node57472x60074,node41088x60074,by simp⟩

theorem node696448x961194 : directEndpoint [8,6,2,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],252),([8,4,2,2,2],560),([8,6,2,1,1],-280),([8,6,2,2],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x240298,node174208x240298,node237696x240298,node172160x240298,by simp⟩

theorem node5382272x7689556 : directEndpoint [8,6,4,3,2] [3,2,2,2,2,2,2,2,2,2,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],1260),([8,6,4,1,1],-1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x961194,node925824x961194,by simp⟩

theorem node122822784x123032904 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,2,2,2,2,2,2,2,2,2,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-420),([8,3,3,3,2,2,1,1],1260),([8,6,4,1,1,1,1,1],-1260),([8,6,4,3,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x7689556,node7677056x7689556,node8265856x7689556,node5382272x7689556,by simp⟩

theorem pass123032904 : sourceCheck [4,3,2,2,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032904]
  decide +kernel

theorem node30036x32762 : directEndpoint [3,2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1287 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8020x8190 : directEndpoint [3,2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-924 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x8190 : directEndpoint [5,2,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-693 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7504x8190 : directEndpoint [5,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x32762 : directEndpoint [5,2,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (825 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],-924),([5,2,1,1,1,1,1,1],-693),([5,2,2,2,1,1],-1056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8190,node8144x8190,node7504x8190,by simp⟩

theorem node21840x32762 : directEndpoint [5,2,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (308 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x131050 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],1287),([5,2,2,2,1,1,1,1],825),([5,2,2,2,2,2],308)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32762,node32080x32762,node21840x32762,by simp⟩

theorem node959632x1048404 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131050,by simp⟩

theorem node961040x1048404 : directEndpoint [5,5,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (5500 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-4830),([5,2,2,2,2,2,1,1],154),([5,5,2,1,1,1,1,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131050,node120144x131050,node129552x131050,by simp⟩

theorem node7676432x8387236 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-5654 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],154),([5,5,2,2,2,2,1,1],5500)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048404,node961040x1048404,by simp⟩

theorem node961152x1048404 : directEndpoint [8,2,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],154),([8,2,2,1,1,1,1,1],506)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131050,node129664x131050,by simp⟩

theorem node7677056x8387236 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (814 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],154),([8,2,2,2,2,2,1,1],660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048404,node961152x1048404,by simp⟩

theorem node30752x32762 : directEndpoint [6,6,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (308 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30848x32762 : directEndpoint [8,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (825 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node24704x32762 : directEndpoint [8,6,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1287 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x131050 : directEndpoint [8,6,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-154 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1],308),([8,4,1,1,1],825),([8,6,1],1287)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30752x32762,node30848x32762,node24704x32762,by simp⟩

theorem node1040512x1048404 : directEndpoint [8,6,1,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-660 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],-506),([8,6,1,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x131050,node123008x131050,by simp⟩

theorem node925824x1048404 : directEndpoint [8,6,4,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-154 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123008x131050,by simp⟩

theorem node8265856x8387236 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-814 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-660),([8,6,4,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1048404,node925824x1048404,by simp⟩

theorem node696448x1048404 : directEndpoint [8,6,2,2,2] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-5500 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],-516),([8,6,1,1,1],-154),([8,6,2,1],4830)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x131050,node123008x131050,node106624x131050,by simp⟩

theorem node5382272x8387236 : directEndpoint [8,6,4,3,2] [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (5654 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],-5500),([8,6,4,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1048404,node925824x1048404,by simp⟩

theorem node122822784x134195784 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (9680 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-5654),([8,3,3,3,2,2,1,1],814),([8,6,4,1,1,1,1,1],-814),([8,6,4,3,2],5654)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8387236,node7677056x8387236,node8265856x8387236,node5382272x8387236,by simp⟩

theorem pass134195784 : sourceCheck [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195784]
  decide +kernel

#print axioms pass134195784
end
end KiwiLean.S0047.FiniteAtlas27
