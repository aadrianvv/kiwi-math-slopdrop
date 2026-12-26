import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree21

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node239908x240296 : directEndpoint [3,3,3,3,2,2,1,1] [4,2,2,2,2,2,2,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([3,3,3,1,1,1,1,1],-45),([3,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15018,node16164x15018,node10532x15018,by simp⟩

theorem node240272x240296 : directEndpoint [5,3,2,2,2,2,1,1] [4,2,2,2,2,2,2,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([5,3,1,1,1,1,1,1],-50),([5,3,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15018,node16272x15018,node10896x15018,by simp⟩

theorem node258320x240296 : directEndpoint [5,4,4,1,1,1,1,1] [4,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-45),([5,3,1,1,1,1,1,1],-50),([5,4,4,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x15018,node16272x15018,node12560x15018,by simp⟩

theorem node168208x240296 : directEndpoint [5,4,4,3,2] [4,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],15),([5,4,4,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x15018,node10896x15018,node12560x15018,by simp⟩

theorem node3838224x3844744 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,2,2,2,2,2,2,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-60),([5,3,2,2,2,2,1,1],60),([5,4,4,1,1,1,1,1],-20),([5,4,4,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x240296,node240272x240296,node258320x240296,node168208x240296,by simp⟩

theorem node205328x240296 : directEndpoint [5,5,4,3,1] [4,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],25),([5,5,2,1,1],15),([5,5,4],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x15018,node14864x15018,node8720x15018,by simp⟩

theorem node205952x240296 : directEndpoint [8,3,3,3,1] [4,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],25),([8,2,2,1,1],-50),([8,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x15018,node14976x15018,node9344x15018,by simp⟩

theorem node8320x15018 : directEndpoint [8,6] [2,2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x240296 : directEndpoint [8,6,2,1,1] [4,2,2,2,2,2,2,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],15),([8,2,2,1,1],-50),([8,6],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x15018,node14976x15018,node8320x15018,by simp⟩

theorem node139392x240296 : directEndpoint [8,6,4] [4,2,2,2,2,2,2,1,1] = (60 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3844744 : directEndpoint [8,6,4,3,1] [4,4,2,2,2,2,2,2,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],20),([8,3,3,3,1],20),([8,6,2,1,1],-60),([8,6,4],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x240296,node205952x240296,node237696x240296,node139392x240296,by simp⟩

theorem node122822784x123031824 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,2,2,2,2,2,2,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-40),([8,6,4,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3844744,node3285120x3844744,by simp⟩

theorem pass123031824 : sourceCheck [5,4,4,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123031824]
  decide +kernel

theorem node122822784x134195872 : directEndpoint [8,6,4,3,2,2,1,1] [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-72160 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-36080),([8,6,2,1,1,1,1,1],36080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096810,node2072704x2096810,by simp⟩

theorem pass134195872 : sourceCheck [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195872]
  decide +kernel

theorem node122822784x128625312 : directEndpoint [8,6,4,3,2,2,1,1] [6,2,2,2,2,2,2,2,2,2,1,1,1] = (-3360 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1680),([8,6,2,1,1,1,1,1],1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2009770,node2072704x2009770,by simp⟩

theorem pass128625312 : sourceCheck [6,2,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128625312]
  decide +kernel

theorem node64800x65450 : directEndpoint [6,3,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node62592x65450 : directEndpoint [8,3,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x261802 : directEndpoint [8,3,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,2,1,1,1,1,1],0),([8,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64800x65450,node62592x65450,by simp⟩

theorem node1922176x2094420 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1240 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],1240),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x261802,node259200x261802,by simp⟩

theorem node2072704x2094420 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1240 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-1240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x261802,node237696x261802,by simp⟩

theorem node122822784x134042912 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2480 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],1240),([8,6,2,1,1,1,1,1],-1240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2094420,node2072704x2094420,by simp⟩

theorem pass134042912 : sourceCheck [6,3,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042912]
  decide +kernel

theorem node64800x43690 : directEndpoint [6,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node62592x43690 : directEndpoint [8,3,2,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x174762 : directEndpoint [8,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,2,1,1,1,1,1],0),([8,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64800x43690,node62592x43690,by simp⟩

theorem node1922176x1398100 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,2,2] = (840 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],840),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x174762,node259200x174762,by simp⟩

theorem node2072704x1398100 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,2,2,2,2,2,2,2,2] = (-840 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-840)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x174762,node237696x174762,by simp⟩

theorem node122822784x89478432 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,2,2,2,2,2,2,2,2,2] = (1680 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],840),([8,6,2,1,1,1,1,1],-840)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1398100,node2072704x1398100,by simp⟩

theorem pass89478432 : sourceCheck [6,3,2,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89478432]
  decide +kernel

theorem node1922176x2095784 : directEndpoint [8,3,2,2,2,2,1,1] [4,2,2,2,2,1,1,1,1,1,1,1,1,1] = (416 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],408),([8,3,1,1,1,1,1,1],1096),([8,3,2,2,2],1104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130986,node130176x130986,node87168x130986,by simp⟩

theorem node2072704x2095784 : directEndpoint [8,6,2,1,1,1,1,1] [4,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-416 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],1104),([8,2,2,1,1,1,1,1],1096),([8,6,2,1],408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130986,node129664x130986,node106624x130986,by simp⟩

theorem node122822784x134130208 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,2,2,2,2,1,1,1,1,1,1,1,1,1] = (832 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],416),([8,6,2,1,1,1,1,1],-416)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095784,node2072704x2095784,by simp⟩

theorem pass134130208 : sourceCheck [6,4,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134130208]
  decide +kernel

theorem node1922176x2075304 : directEndpoint [8,3,2,2,2,2,1,1] [4,2,2,2,2,2,2,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-20),([8,3,1,1,1,1,1,1],-60),([8,3,2,2,2],200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129706,node130176x129706,node87168x129706,by simp⟩

theorem node2072704x2075304 : directEndpoint [8,6,2,1,1,1,1,1] [4,2,2,2,2,2,2,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],200),([8,2,2,1,1,1,1,1],-60),([8,6,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x129706,node129664x129706,node106624x129706,by simp⟩

theorem node122822784x132819488 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,2,2,2,2,2,2,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],240),([8,6,2,1,1,1,1,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2075304,node2072704x2075304,by simp⟩

theorem pass132819488 : sourceCheck [6,4,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819488]
  decide +kernel

theorem node9360x16382 : directEndpoint [5,3,3,3] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (165 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58512x65530 : directEndpoint [5,3,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1056 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],-1485),([5,3,2,2,1,1],-5346),([5,3,3,1,1,1],-2640),([5,3,3,3],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x16382,node14992x16382,node15504x16382,node9360x16382,by simp⟩

theorem node255120x262122 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1100 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],3124),([5,3,2,2,1,1,1,1],4400),([5,3,3,1,1,1,1,1],1232),([5,3,3,3,1,1],1056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x65530,node64144x65530,node64656x65530,node58512x65530,by simp⟩

theorem node173200x262122 : directEndpoint [5,3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (352 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],2112),([5,3,2,2,2,2],1936),([5,3,3,3,1,1],1056),([5,3,3,3,2],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x65530,node43664x65530,node58512x65530,node42128x65530,by simp⟩

theorem node959632x1048490 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-9064 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-10692),([5,3,2,2,2,2,1,1],-880),([5,3,3,3,1,1,1,1],-1100),([5,3,3,3,2,2],352)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262122,node240272x262122,node255120x262122,node173200x262122,by simp⟩

theorem node57888x65530 : directEndpoint [6,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node34848x65530 : directEndpoint [6,6,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231456x262122 : directEndpoint [6,6,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-352 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],1232),([6,4,4,1,1],1056),([6,6,2,1,1],1936),([6,6,4],2112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65530,node57888x65530,node59424x65530,node34848x65530,by simp⟩

theorem node34944x65530 : directEndpoint [8,4,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3124 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231552x262122 : directEndpoint [8,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1100 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],1056),([8,3,3,1,1],1232),([8,4,2,1,1],4400),([8,4,4],3124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x65530,node58496x65530,node59520x65530,node34944x65530,by simp⟩

theorem node925824x1048490 : directEndpoint [8,6,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-9064 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],-352),([8,4,4,1,1],1100),([8,6,2,1,1],880),([8,6,4],10692)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x262122,node231552x262122,node237696x262122,node139392x262122,by simp⟩

theorem node122822784x134206784 : directEndpoint [8,6,4,3,2,2,1,1] [7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-18128 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-9064),([8,6,4,1,1],-9064)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048490,node925824x1048490,by simp⟩

theorem pass134206784 : sourceCheck [7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134206784]
  decide +kernel

theorem node58512x65450 : directEndpoint [5,3,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],-81),([5,3,2,2,1,1],270),([5,3,3,1,1,1],16),([5,3,3,3],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x16362,node14992x16362,node15504x16362,node9360x16362,by simp⟩

theorem node255120x261802 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1100 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],204),([5,3,2,2,1,1,1,1],-680),([5,3,3,1,1,1,1,1],-168),([5,3,3,3,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x65450,node64144x65450,node64656x65450,node58512x65450,by simp⟩

theorem node173200x261802 : directEndpoint [5,3,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (512 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],120),([5,3,2,2,2,2],-176),([5,3,3,3,1,1],-384),([5,3,3,3,2],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x65450,node43664x65450,node58512x65450,node42128x65450,by simp⟩

theorem node959632x1047210 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3560 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-708),([5,3,2,2,2,2,1,1],1240),([5,3,3,3,1,1,1,1],1100),([5,3,3,3,2,2],512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261802,node240272x261802,node255120x261802,node173200x261802,by simp⟩

theorem node8736x16362 : directEndpoint [6,4,4] [2,2,2,1,1,1,1,1,1,1,1] = (81 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x65450 : directEndpoint [6,4,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-49),([6,3,3,1,1],-16),([6,4,2,1,1],-270),([6,4,4],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16362,node14624x16362,node14880x16362,node8736x16362,by simp⟩

theorem node231456x261802 : directEndpoint [6,6,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-512 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-168),([6,4,4,1,1],-384),([6,6,2,1,1],-176),([6,6,4],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65450,node57888x65450,node59424x65450,node34848x65450,by simp⟩

theorem node231552x261802 : directEndpoint [8,4,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1100 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],-384),([8,3,3,1,1],-168),([8,4,2,1,1],-680),([8,4,4],204)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x65450,node58496x65450,node59520x65450,node34944x65450,by simp⟩

theorem node925824x1047210 : directEndpoint [8,6,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3560 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],-512),([8,4,4,1,1],-1100),([8,6,2,1,1],-1240),([8,6,4],708)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x261802,node231552x261802,node237696x261802,node139392x261802,by simp⟩

theorem node122822784x134042944 : directEndpoint [8,6,4,3,2,2,1,1] [7,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-7120 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-3560),([8,6,4,1,1],-3560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047210,node925824x1047210,by simp⟩

theorem pass134042944 : sourceCheck [7,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042944]
  decide +kernel

theorem node58512x64170 : directEndpoint [5,3,3,3,1,1] [2,2,2,2,2,2,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],-5),([5,3,2,2,1,1],-18),([5,3,3,1,1,1],48),([5,3,3,3],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x16042,node14992x16042,node15504x16042,node9360x16042,by simp⟩

theorem node255120x256682 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],36),([5,3,2,2,1,1,1,1],0),([5,3,3,1,1,1,1,1],-80),([5,3,3,3,1,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x64170,node64144x64170,node64656x64170,node58512x64170,by simp⟩

theorem node173200x256682 : directEndpoint [5,3,3,3,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],0),([5,3,2,2,2,2],48),([5,3,3,3,1,1],96),([5,3,3,3,2],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x64170,node43664x64170,node58512x64170,node42128x64170,by simp⟩

theorem node959632x1026730 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-84),([5,3,2,2,2,2,1,1],0),([5,3,3,3,1,1,1,1],-140),([5,3,3,3,2,2],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x256682,node240272x256682,node255120x256682,node173200x256682,by simp⟩

theorem node8736x16042 : directEndpoint [6,4,4] [2,2,2,2,2,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x64170 : directEndpoint [6,4,4,1,1] [2,2,2,2,2,2,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],35),([6,3,3,1,1],-48),([6,4,2,1,1],18),([6,4,4],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16042,node14624x16042,node14880x16042,node8736x16042,by simp⟩

theorem node231456x256682 : directEndpoint [6,6,4,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-80),([6,4,4,1,1],96),([6,6,2,1,1],48),([6,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x64170,node57888x64170,node59424x64170,node34848x64170,by simp⟩

theorem node231552x256682 : directEndpoint [8,4,4,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],96),([8,3,3,1,1],-80),([8,4,2,1,1],0),([8,4,4],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x64170,node58496x64170,node59520x64170,node34944x64170,by simp⟩

theorem node925824x1026730 : directEndpoint [8,6,4,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],224),([8,4,4,1,1],140),([8,6,2,1,1],0),([8,6,4],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x256682,node231552x256682,node237696x256682,node139392x256682,by simp⟩

theorem node122822784x131421504 : directEndpoint [8,6,4,3,2,2,1,1] [7,2,2,2,2,2,2,2,2,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],280),([8,6,4,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026730,node925824x1026730,by simp⟩

theorem pass131421504 : sourceCheck [7,2,2,2,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131421504]
  decide +kernel

theorem node58512x43690 : directEndpoint [5,3,3,3,1,1] [2,2,2,2,2,2,2,2] = (-448 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1],-105),([5,3,2,2,1,1],126),([5,3,3,1,1,1],-112),([5,3,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14628x10922,node14992x10922,node15504x10922,node9360x10922,by simp⟩

theorem node255120x174762 : directEndpoint [5,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (1260 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1,1],252),([5,3,2,2,1,1,1,1],-280),([5,3,3,1,1,1,1,1],280),([5,3,3,3,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63780x43690,node64144x43690,node64656x43690,node58512x43690,by simp⟩

theorem node173200x174762 : directEndpoint [5,3,3,3,2,2] [2,2,2,2,2,2,2,2,2] = (1344 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2],280),([5,3,2,2,2,2],-336),([5,3,3,3,1,1],-448),([5,3,3,3,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43300x43690,node43664x43690,node58512x43690,node42128x43690,by simp⟩

theorem node959632x699050 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-4200 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-756),([5,3,2,2,2,2,1,1],840),([5,3,3,3,1,1,1,1],1260),([5,3,3,3,2,2],1344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x174762,node240272x174762,node255120x174762,node173200x174762,by simp⟩

theorem node8736x10922 : directEndpoint [6,4,4] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57888x43690 : directEndpoint [6,4,4,1,1] [2,2,2,2,2,2,2,2] = (-448 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-105),([6,3,3,1,1],112),([6,4,2,1,1],-126),([6,4,4],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x10922,node14624x10922,node14880x10922,node8736x10922,by simp⟩

theorem node231456x174762 : directEndpoint [6,6,4,1,1] [2,2,2,2,2,2,2,2,2] = (-1344 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],280),([6,4,4,1,1],-448),([6,6,2,1,1],-336),([6,6,4],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x43690,node57888x43690,node59424x43690,node34848x43690,by simp⟩

theorem node231552x174762 : directEndpoint [8,4,4,1,1] [2,2,2,2,2,2,2,2,2] = (-1260 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1],-448),([8,3,3,1,1],280),([8,4,2,1,1],-280),([8,4,4],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57888x43690,node58496x43690,node59520x43690,node34944x43690,by simp⟩

theorem node925824x699050 : directEndpoint [8,6,4,1,1] [2,2,2,2,2,2,2,2,2,2] = (-4200 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],-1344),([8,4,4,1,1],-1260),([8,6,2,1,1],-840),([8,6,4],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x174762,node231552x174762,node237696x174762,node139392x174762,by simp⟩

theorem node122822784x89478464 : directEndpoint [8,6,4,3,2,2,1,1] [7,2,2,2,2,2,2,2,2,2,2] = (-8400 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-4200),([8,6,4,1,1],-4200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x699050,node925824x699050,by simp⟩

theorem pass89478464 : sourceCheck [7,2,2,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89478464]
  decide +kernel

theorem node122822784x134173952 : directEndpoint [8,6,4,3,2,2,1,1] [9,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (12048 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-3720),([8,3,2,1,1,1,1,1],4608),([8,6,2,1,1],-3720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x262058,node259200x262058,node237696x262058,by simp⟩

theorem pass134173952 : sourceCheck [9,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173952]
  decide +kernel

theorem node122822784x133518592 : directEndpoint [8,6,4,3,2,2,1,1] [9,2,2,2,2,2,2,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-320),([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x260778,node259200x260778,node237696x260778,by simp⟩

theorem pass133518592 : sourceCheck [9,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133518592]
  decide +kernel

theorem node122822784x123032832 : directEndpoint [8,6,4,3,2,2,1,1] [9,2,2,2,2,2,2,2,2,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-280),([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x240298,node259200x240298,node237696x240298,by simp⟩

theorem pass123032832 : sourceCheck [9,2,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032832]
  decide +kernel

#print axioms pass123032832
end
end KiwiLean.S0047.FiniteAtlas27
