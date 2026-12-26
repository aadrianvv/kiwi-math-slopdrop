import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree12

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node27300x32766 : directEndpoint [3,3,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6435 : ℤ) := by
  decide +kernel

theorem node31012x32766 : directEndpoint [3,3,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5005 : ℤ) := by
  decide +kernel

theorem node108836x131066 : directEndpoint [3,3,3,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11440 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-6435),([3,3,3,3,1,1,1],-5005)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32766,node31012x32766,by simp⟩

theorem node31376x32766 : directEndpoint [5,3,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-22815 : ℤ) := by
  decide +kernel

theorem node109200x131066 : directEndpoint [5,3,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (16380 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-6435),([5,3,2,2,1,1,1],-22815)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32766,node31376x32766,by simp⟩

theorem node25744x32766 : directEndpoint [5,3,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2860 : ℤ) := by
  decide +kernel

theorem node124048x131066 : directEndpoint [5,3,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7800 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],-5005),([5,3,2,2,1,1,1],-22815),([5,3,3,1,1,1,1],-12870),([5,3,3,3,1],-2860)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32766,node31376x32766,node31888x32766,node25744x32766,by simp⟩

theorem node435344x524266 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12740 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],11440),([5,3,2,2,2,2,1],16380),([5,3,3,3,1,1,1],7800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x131066,node109200x131066,node124048x131066,by simp⟩

theorem node27200x32766 : directEndpoint [7,3,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13650 : ℤ) := by
  decide +kernel

theorem node125504x131066 : directEndpoint [7,3,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-36960 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1,1,1],-22815),([7,3,1,1,1,1,1],495),([7,3,2,2,1],13650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31376x32766,node32320x32766,node27200x32766,by simp⟩

theorem node436800x524266 : directEndpoint [7,3,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (53340 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1],16380),([7,3,2,2,1,1,1],-36960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109200x131066,node125504x131066,by simp⟩

theorem node102976x131066 : directEndpoint [7,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-3640 : ℤ) := by
  decide +kernel

theorem node496192x524266 : directEndpoint [7,3,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (23650 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1],7800),([7,3,2,2,1,1,1],-36960),([7,3,3,1,1,1,1],-24750),([7,3,3,3,1],-3640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124048x131066,node125504x131066,node127552x131066,node102976x131066,by simp⟩

theorem node1741376x2097066 : directEndpoint [7,3,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-89730 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-12740),([7,3,2,2,2,2,1],53340),([7,3,3,3,1,1,1],23650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x524266,node436800x524266,node496192x524266,by simp⟩

theorem node32016x32766 : directEndpoint [5,4,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-13650 : ℤ) := by
  decide +kernel

theorem node28944x32766 : directEndpoint [5,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2860 : ℤ) := by
  decide +kernel

theorem node127248x131066 : directEndpoint [5,4,4,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-3640 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-12870),([5,4,2,1,1,1,1],-13650),([5,4,4,1,1],2860)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32766,node32016x32766,node28944x32766,by simp⟩

theorem node29760x32766 : directEndpoint [7,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (22815 : ℤ) := by
  decide +kernel

theorem node128064x131066 : directEndpoint [7,4,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-36960 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1],-13650),([7,2,2,1,1,1,1],-495),([7,4,2,1,1],22815)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32016x32766,node32064x32766,node29760x32766,by simp⟩

theorem node115776x131066 : directEndpoint [7,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7800 : ℤ) := by
  decide +kernel

theorem node508992x524266 : directEndpoint [7,4,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-23650 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],-3640),([7,3,3,1,1,1,1],-24750),([7,4,2,1,1,1,1],-36960),([7,4,4,1,1],7800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x131066,node127552x131066,node128064x131066,node115776x131066,by simp⟩

theorem node118848x131066 : directEndpoint [7,6,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (16380 : ℤ) := by
  decide +kernel

theorem node512064x524266 : directEndpoint [7,6,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-53340 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1,1,1],-36960),([7,6,2,1,1],16380)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128064x131066,node118848x131066,by simp⟩

theorem node69696x131066 : directEndpoint [7,6,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11440 : ℤ) := by
  decide +kernel

theorem node462912x524266 : directEndpoint [7,6,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12740 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],7800),([7,6,2,1,1],16380),([7,6,4],11440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x131066,node118848x131066,node69696x131066,by simp⟩

theorem node2035776x2097066 : directEndpoint [7,6,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-89730 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1,1,1],-23650),([7,6,2,1,1,1,1],-53340),([7,6,4,1,1],12740)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node508992x524266,node512064x524266,node462912x524266,by simp⟩

theorem node55644224x67106128 : directEndpoint [7,6,4,4,2,2,1] [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-179460 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-89730),([7,6,4,1,1,1,1],-89730)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2097066,node2035776x2097066,by simp⟩

theorem pass67106128 : sourceCheck [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67106128]
  decide +kernel

theorem node27200x32746 : directEndpoint [7,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],-190),([7,3,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6800x8186,node7744x8186,by simp⟩

theorem node125504x130986 : directEndpoint [7,3,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1,1,1],729),([7,3,1,1,1,1,1],-153),([7,3,2,2,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31376x32746,node32320x32746,node27200x32746,by simp⟩

theorem node436800x523946 : directEndpoint [7,3,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2100 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1],-1148),([7,3,2,2,1,1,1],952)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109200x130986,node125504x130986,by simp⟩

theorem node102976x130986 : directEndpoint [7,3,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],156),([7,3,2,2,1],-70),([7,3,3,1,1],-198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32746,node27200x32746,node29248x32746,by simp⟩

theorem node496192x523946 : directEndpoint [7,3,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1850 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1],-960),([7,3,2,2,1,1,1],952),([7,3,3,1,1,1,1],90),([7,3,3,3,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124048x130986,node125504x130986,node127552x130986,node102976x130986,by simp⟩

theorem node1741376x2095786 : directEndpoint [7,3,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (6750 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],2800),([7,3,2,2,2,2,1],-2100),([7,3,3,3,1,1,1],-1850)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x523946,node436800x523946,node496192x523946,by simp⟩

theorem node32016x32746 : directEndpoint [5,4,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-120),([5,4,2,1,1],-190)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8186,node7440x8186,by simp⟩

theorem node127248x130986 : directEndpoint [5,4,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],198),([5,4,2,1,1,1,1],70),([5,4,4,1,1],-156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32746,node32016x32746,node28944x32746,by simp⟩

theorem node128064x130986 : directEndpoint [7,4,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1],70),([7,2,2,1,1,1,1],153),([7,4,2,1,1],-729)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32016x32746,node32064x32746,node29760x32746,by simp⟩

theorem node508992x523946 : directEndpoint [7,4,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1850 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],28),([7,3,3,1,1,1,1],90),([7,4,2,1,1,1,1],952),([7,4,4,1,1],-960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x130986,node127552x130986,node128064x130986,node115776x130986,by simp⟩

theorem node512064x523946 : directEndpoint [7,6,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2100 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1,1,1],952),([7,6,2,1,1],-1148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128064x130986,node118848x130986,by simp⟩

theorem node2035776x2095786 : directEndpoint [7,6,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (6750 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1,1,1],1850),([7,6,2,1,1,1,1],2100),([7,6,4,1,1],-2800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node508992x523946,node512064x523946,node462912x523946,by simp⟩

theorem node55644224x67065168 : directEndpoint [7,6,4,4,2,2,1] [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (13500 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],6750),([7,6,4,1,1,1,1],6750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2095786,node2035776x2095786,by simp⟩

theorem pass67065168 : sourceCheck [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67065168]
  decide +kernel

theorem node27200x32426 : directEndpoint [7,3,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],10),([7,3,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6800x8106,node7744x8106,by simp⟩

theorem node125504x129706 : directEndpoint [7,3,2,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1,1,1],-15),([7,3,1,1,1,1,1],95),([7,3,2,2,1],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31376x32426,node32320x32426,node27200x32426,by simp⟩

theorem node436800x518826 : directEndpoint [7,3,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1],-20),([7,3,2,2,1,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109200x129706,node125504x129706,by simp⟩

theorem node102976x129706 : directEndpoint [7,3,3,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-60),([7,3,2,2,1],50),([7,3,3,1,1],-130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32426,node27200x32426,node29248x32426,by simp⟩

theorem node496192x518826 : directEndpoint [7,3,3,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (1050 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1],200),([7,3,2,2,1,1,1],-160),([7,3,3,1,1,1,1],450),([7,3,3,3,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124048x129706,node125504x129706,node127552x129706,node102976x129706,by simp⟩

theorem node1741376x2075306 : directEndpoint [7,3,3,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1330 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-140),([7,3,2,2,2,2,1],140),([7,3,3,3,1,1,1],1050)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x518826,node436800x518826,node496192x518826,by simp⟩

theorem node32016x32426 : directEndpoint [5,4,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-40),([5,4,2,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8106,node7440x8106,by simp⟩

theorem node127248x129706 : directEndpoint [5,4,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],130),([5,4,2,1,1,1,1],-50),([5,4,4,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32426,node32016x32426,node28944x32426,by simp⟩

theorem node128064x129706 : directEndpoint [7,4,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1],-50),([7,2,2,1,1,1,1],-95),([7,4,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32016x32426,node32064x32426,node29760x32426,by simp⟩

theorem node508992x518826 : directEndpoint [7,4,4,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-1050 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],-240),([7,3,3,1,1,1,1],450),([7,4,2,1,1,1,1],-160),([7,4,4,1,1],200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x129706,node127552x129706,node128064x129706,node115776x129706,by simp⟩

theorem node512064x518826 : directEndpoint [7,6,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1,1,1],-160),([7,6,2,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128064x129706,node118848x129706,by simp⟩

theorem node2035776x2075306 : directEndpoint [7,6,4,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1330 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1,1,1],-1050),([7,6,2,1,1,1,1],-140),([7,6,4,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node508992x518826,node512064x518826,node462912x518826,by simp⟩

theorem node55644224x66409808 : directEndpoint [7,6,4,4,2,2,1] [5,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-2660 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-1330),([7,6,4,1,1,1,1],-1330)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2075306,node2035776x2075306,by simp⟩

theorem pass66409808 : sourceCheck [5,2,2,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66409808]
  decide +kernel

theorem node1700x1706 : directEndpoint [3,3,2,2,1] [2,2,2,2,2,1] = (-10 : ℤ) := by
  decide +kernel

theorem node7844x6826 : directEndpoint [3,3,2,2,1,1,1] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],-5),([3,3,1,1,1,1,1],-15),([3,3,2,2,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x1706,node2020x1706,node1700x1706,by simp⟩

theorem node27300x27306 : directEndpoint [3,3,2,2,2,2,1] [2,2,2,2,2,2,2,1] = (-35 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],5),([3,3,2,2,1,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x6826,node7844x6826,by simp⟩

theorem node6436x6826 : directEndpoint [3,3,3,3,1] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  decide +kernel

theorem node31012x27306 : directEndpoint [3,3,3,3,1,1,1] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],30),([3,3,3,1,1,1,1],-45),([3,3,3,3,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x6826,node7972x6826,node6436x6826,by simp⟩

theorem node108836x109226 : directEndpoint [3,3,3,3,2,2,1] [2,2,2,2,2,2,2,2,1] = (140 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-35),([3,3,3,3,1,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x27306,node31012x27306,by simp⟩

theorem node6800x6826 : directEndpoint [5,3,2,2,1] [2,2,2,2,2,2,1] = (-30 : ℤ) := by
  decide +kernel

theorem node31376x27306 : directEndpoint [5,3,2,2,1,1,1] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],30),([5,3,1,1,1,1,1],-45),([5,3,2,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x6826,node8080x6826,node6800x6826,by simp⟩

theorem node109200x109226 : directEndpoint [5,3,2,2,2,2,1] [2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-35),([5,3,2,2,1,1,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x27306,node31376x27306,by simp⟩

theorem node25744x27306 : directEndpoint [5,3,3,3,1] [2,2,2,2,2,2,2,1] = (140 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],30),([5,3,2,2,1],-30),([5,3,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x6826,node6800x6826,node7312x6826,by simp⟩

theorem node124048x109226 : directEndpoint [5,3,3,3,1,1,1] [2,2,2,2,2,2,2,2,1] = (-560 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],-105),([5,3,2,2,1,1,1],105),([5,3,3,1,1,1,1],-210),([5,3,3,3,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x27306,node31376x27306,node31888x27306,node25744x27306,by simp⟩

theorem node435344x436906 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,2,2,2,2,2,2,1] = (840 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],140),([5,3,2,2,2,2,1],-140),([5,3,3,3,1,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x109226,node109200x109226,node124048x109226,by simp⟩

theorem node27200x27306 : directEndpoint [7,3,2,2,1] [2,2,2,2,2,2,2,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],-30),([7,3,1,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6800x6826,node7744x6826,by simp⟩

theorem node125504x109226 : directEndpoint [7,3,2,2,1,1,1] [2,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1,1,1],105),([7,3,1,1,1,1,1],-105),([7,3,2,2,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31376x27306,node32320x27306,node27200x27306,by simp⟩

theorem node436800x436906 : directEndpoint [7,3,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1],-140),([7,3,2,2,1,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109200x109226,node125504x109226,by simp⟩

theorem node102976x109226 : directEndpoint [7,3,3,3,1] [2,2,2,2,2,2,2,2,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],140),([7,3,2,2,1],-70),([7,3,3,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x27306,node27200x27306,node29248x27306,by simp⟩

theorem node496192x436906 : directEndpoint [7,3,3,3,1,1,1] [2,2,2,2,2,2,2,2,2,1] = (-1890 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1],-560),([7,3,2,2,1,1,1],280),([7,3,3,1,1,1,1],-630),([7,3,3,3,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124048x109226,node125504x109226,node127552x109226,node102976x109226,by simp⟩

theorem node1741376x1747626 : directEndpoint [7,3,3,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,1] = (3150 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],840),([7,3,2,2,2,2,1],-420),([7,3,3,3,1,1,1],-1890)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x436906,node436800x436906,node496192x436906,by simp⟩

theorem node7440x6826 : directEndpoint [5,4,2,1,1] [2,2,2,2,2,2,1] = (-30 : ℤ) := by
  decide +kernel

theorem node32016x27306 : directEndpoint [5,4,2,1,1,1,1] [2,2,2,2,2,2,2,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],40),([5,4,2,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x6826,node7440x6826,by simp⟩

theorem node4368x6826 : directEndpoint [5,4,4] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  decide +kernel

theorem node28944x27306 : directEndpoint [5,4,4,1,1] [2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],80),([5,4,2,1,1],-30),([5,4,4],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x6826,node7440x6826,node4368x6826,by simp⟩

theorem node127248x109226 : directEndpoint [5,4,4,1,1,1,1] [2,2,2,2,2,2,2,2,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-210),([5,4,2,1,1,1,1],70),([5,4,4,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x27306,node32016x27306,node28944x27306,by simp⟩

theorem node5184x6826 : directEndpoint [7,4,2] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  decide +kernel

theorem node29760x27306 : directEndpoint [7,4,2,1,1] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1],-30),([7,2,2,1,1],-45),([7,4,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7440x6826,node7488x6826,node5184x6826,by simp⟩

theorem node128064x109226 : directEndpoint [7,4,2,1,1,1,1] [2,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1],70),([7,2,2,1,1,1,1],105),([7,4,2,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32016x27306,node32064x27306,node29760x27306,by simp⟩

theorem node17472x27306 : directEndpoint [7,4,4] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  decide +kernel

theorem node115776x109226 : directEndpoint [7,4,4,1,1] [2,2,2,2,2,2,2,2,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],-140),([7,3,3,1,1],210),([7,4,2,1,1],-105),([7,4,4],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x27306,node29248x27306,node29760x27306,node17472x27306,by simp⟩

theorem node508992x436906 : directEndpoint [7,4,4,1,1,1,1] [2,2,2,2,2,2,2,2,2,1] = (1890 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],420),([7,3,3,1,1,1,1],-630),([7,4,2,1,1,1,1],280),([7,4,4,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x109226,node127552x109226,node128064x109226,node115776x109226,by simp⟩

theorem node20544x27306 : directEndpoint [7,6,2] [2,2,2,2,2,2,2,1] = (35 : ℤ) := by
  decide +kernel

theorem node118848x109226 : directEndpoint [7,6,2,1,1] [2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1],-105),([7,6,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29760x27306,node20544x27306,by simp⟩

theorem node512064x436906 : directEndpoint [7,6,2,1,1,1,1] [2,2,2,2,2,2,2,2,2,1] = (420 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1,1,1],280),([7,6,2,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128064x109226,node118848x109226,by simp⟩

theorem node69696x109226 : directEndpoint [7,6,4] [2,2,2,2,2,2,2,2,1] = (140 : ℤ) := by
  refine certified_endpoint [([7,4,4],105),([7,6,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node17472x27306,node20544x27306,by simp⟩

theorem node462912x436906 : directEndpoint [7,6,4,1,1] [2,2,2,2,2,2,2,2,2,1] = (-840 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],-560),([7,6,2,1,1],-140),([7,6,4],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x109226,node118848x109226,node69696x109226,by simp⟩

theorem node2035776x1747626 : directEndpoint [7,6,4,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1] = (3150 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1,1,1],1890),([7,6,2,1,1,1,1],420),([7,6,4,1,1],-840)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node508992x436906,node512064x436906,node462912x436906,by simp⟩

theorem node55644224x55924048 : directEndpoint [7,6,4,4,2,2,1] [5,2,2,2,2,2,2,2,2,2,2,1] = (6300 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],3150),([7,6,4,1,1,1,1],3150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x1747626,node2035776x1747626,by simp⟩

theorem pass55924048 : sourceCheck [5,2,2,2,2,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x55924048]
  decide +kernel

theorem node54600x65514 : directEndpoint [4,3,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-966 : ℤ) := by
  decide +kernel

theorem node15688x16378 : directEndpoint [4,3,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (966 : ℤ) := by
  decide +kernel

theorem node12872x16378 : directEndpoint [4,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (273 : ℤ) := by
  decide +kernel

theorem node62024x65514 : directEndpoint [4,3,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-852 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1],966),([4,3,3,1,1,1,1],387),([4,3,3,3,1],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15688x16378,node15944x16378,node12872x16378,by simp⟩

theorem node217672x262058 : directEndpoint [4,3,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1818 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1],-966),([4,3,3,3,1,1,1],-852)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54600x65514,node62024x65514,by simp⟩

theorem node14912x16378 : directEndpoint [7,3,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-525 : ℤ) := by
  decide +kernel

theorem node10816x16378 : directEndpoint [7,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node43584x65514 : directEndpoint [7,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-105),([7,3,2,1,1],-525),([7,3,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16378,node14912x16378,node10816x16378,by simp⟩

theorem node37440x65514 : directEndpoint [7,3,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],75),([7,3,2,2],84),([7,3,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16378,node10816x16378,node12864x16378,by simp⟩

theorem node168512x262058 : directEndpoint [7,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],378),([7,3,2,2,2],504),([7,3,3,3],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65514,node43584x65514,node37440x65514,by simp⟩

theorem node1741376x2096468 : directEndpoint [7,3,3,3,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (990 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1],1818),([7,2,2,2,2,2,1],-576),([7,3,3,3,2],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node217672x262058,node218432x262058,node168512x262058,by simp⟩

theorem node4004x4094 : directEndpoint [3,3,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-525 : ℤ) := by
  decide +kernel

theorem node3720x4094 : directEndpoint [4,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-135 : ℤ) := by
  decide +kernel

theorem node16008x16378 : directEndpoint [4,4,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-525),([4,2,2,1,1,1,1],-576),([4,4,2,1,1],-135)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x4094,node4008x4094,node3720x4094,by simp⟩

theorem node63624x65514 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],387),([4,4,2,1,1,1,1],84),([4,4,4,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16378,node16008x16378,node14472x16378,by simp⟩

theorem node16016x16378 : directEndpoint [5,3,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-525 : ℤ) := by
  decide +kernel

theorem node64016x65514 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],84),([5,3,2,1,1,1,1],-525),([5,5,2,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16378,node16016x16378,node14864x16378,by simp⟩

theorem node254480x262058 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],-378),([5,5,2,1,1,1,1],-504),([5,5,4,1,1],-378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x65514,node64016x65514,node57872x65514,by simp⟩

theorem node12560x16378 : directEndpoint [5,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (273 : ℤ) := by
  decide +kernel

theorem node13376x16378 : directEndpoint [7,4,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (966 : ℤ) := by
  decide +kernel

theorem node50240x65514 : directEndpoint [7,4,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (852 : ℤ) := by
  refine certified_endpoint [([5,4,4,1],273),([7,3,3,1],387),([7,4,2,1],966)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12560x16378,node12864x16378,node13376x16378,by simp⟩

theorem node53312x65514 : directEndpoint [7,6,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (966 : ℤ) := by
  decide +kernel

theorem node200768x262058 : directEndpoint [7,6,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1818 : ℤ) := by
  refine certified_endpoint [([7,4,4,1],852),([7,6,2,1],966)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node50240x65514,node53312x65514,by simp⟩

theorem node2035776x2096468 : directEndpoint [7,6,4,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (990 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],252),([7,6,1,1,1,1,1],-576),([7,6,4,1],1818)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x262058,node258112x262058,node200768x262058,by simp⟩

theorem node55644224x67086992 : directEndpoint [7,6,4,4,2,2,1] [5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1980 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],990),([7,6,4,1,1,1,1],990)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2096468,node2035776x2096468,by simp⟩

theorem pass67086992 : sourceCheck [5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67086992]
  decide +kernel

#print axioms pass67086992
end
end KiwiLean.S0047.FiniteAtlas26
