import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree9

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x15018 : directEndpoint [2,2,2,2,2,2,1,1] [2,2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4010x3754 : directEndpoint [2,2,2,2,1,1,1,1] [2,2,2,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x3754 : directEndpoint [3,3,1,1,1,1,1,1] [2,2,2,2,2,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3748x3754 : directEndpoint [3,3,2,2,1,1] [2,2,2,2,2,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x15018 : directEndpoint [3,3,2,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],-5),([3,3,1,1,1,1,1,1],-16),([3,3,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x3754,node4068x3754,node3748x3754,by simp⟩

theorem node10916x15018 : directEndpoint [3,3,2,2,2,2] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x60074 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([3,3,2,2,1,1,1,1],36),([3,3,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15018,node16036x15018,node10916x15018,by simp⟩

theorem node4080x3754 : directEndpoint [5,1,1,1,1,1,1,1] [2,2,2,2,2,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3984x3754 : directEndpoint [5,3,1,1,1,1] [2,2,2,2,2,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x15018 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-16),([5,1,1,1,1,1,1,1],-10),([5,3,1,1,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x3754,node4080x3754,node3984x3754,by simp⟩

theorem node14992x15018 : directEndpoint [5,3,2,2,1,1] [2,2,2,2,2,2,1,1] = (-54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x60074 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],36),([5,3,1,1,1,1,1,1],-50),([5,3,2,2,1,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x15018,node16272x15018,node14992x15018,by simp⟩

theorem node10896x15018 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x60074 : directEndpoint [5,3,2,2,2,2] [2,2,2,2,2,2,2,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],15),([5,3,2,2,1,1],-54),([5,3,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x15018,node14992x15018,node10896x15018,by simp⟩

theorem node240272x240298 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-56),([5,3,2,2,1,1,1,1],140),([5,3,2,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x60074,node64144x60074,node43664x60074,by simp⟩

theorem node64800x60074 : directEndpoint [6,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node62592x60074 : directEndpoint [8,3,2,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x240298 : directEndpoint [8,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,2,1,1,1,1,1],0),([8,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64800x60074,node62592x60074,by simp⟩

theorem node1922176x1922388 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-280),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x240298,node259200x240298,by simp⟩

theorem node14864x15018 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14880x15018 : directEndpoint [6,4,2,1,1] [2,2,2,2,2,2,1,1] = (-54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10272x15018 : directEndpoint [6,6,2] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59424x60074 : directEndpoint [6,6,2,1,1] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],15),([6,4,2,1,1],-54),([6,6,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x15018,node14880x15018,node10272x15018,by simp⟩

theorem node14976x15018 : directEndpoint [8,2,2,1,1] [2,2,2,2,2,2,1,1] = (-50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10368x15018 : directEndpoint [8,4,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59520x60074 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-54),([8,2,2,1,1],-50),([8,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14880x15018,node14976x15018,node10368x15018,by simp⟩

theorem node41088x60074 : directEndpoint [8,6,2] [2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x240298 : directEndpoint [8,6,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],-84),([8,4,2,1,1],-140),([8,6,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x60074,node59520x60074,node41088x60074,by simp⟩

theorem node2072704x1922388 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x240298,node237696x240298,by simp⟩

theorem node15376512x15379108 : directEndpoint [8,6,2,2,2,2,1,1] [3,3,2,2,2,2,2,2,2,2,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-280),([8,6,2,1,1,1,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1922388,node2072704x1922388,by simp⟩

theorem node122822784x123032868 : directEndpoint [8,6,4,3,2,2,1,1] [3,3,3,2,2,2,2,2,2,2,2,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x15379108,by simp⟩

theorem pass123032868 : sourceCheck [3,3,3,2,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032868]
  decide +kernel

theorem node479816x524286 : directEndpoint [4,3,3,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1782144 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node510088x524286 : directEndpoint [4,4,4,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1089088 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346248x524286 : directEndpoint [4,4,4,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-777920 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1919112x2097146 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3649152 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-1782144),([4,4,4,3,1,1,1,1],-1089088),([4,4,4,3,2,2],-777920)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524286,node510088x524286,node346248x524286,by simp⟩

theorem node516624x524286 : directEndpoint [5,5,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-693056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node467472x524286 : directEndpoint [5,5,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-311168 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040336x2097146 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (707200 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],-1089088),([5,5,4,1,1,1,1,1],-693056),([5,5,4,3,1,1],-311168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x524286,node516624x524286,node467472x524286,by simp⟩

theorem node336400x524286 : directEndpoint [5,5,4,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1384976x2097146 : directEndpoint [5,5,4,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1089088 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],-777920),([5,5,4,3,1,1],-311168),([5,5,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x524286,node467472x524286,node336400x524286,by simp⟩

theorem node7676432x8388586 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5445440 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],3649152),([5,5,4,3,1,1,1,1],707200),([5,5,4,3,2,2],1089088)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2097146,node2040336x2097146,node1384976x2097146,by simp⟩

theorem node480544x524286 : directEndpoint [6,3,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1843072 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node510240x524286 : directEndpoint [6,3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1496000 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346400x524286 : directEndpoint [6,3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-848640 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1919264x2097146 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2405568 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-1782144),([6,3,2,2,2,2,1,1],-1843072),([6,3,3,3,1,1,1,1],-1496000),([6,3,3,3,2,2],-848640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524286,node480544x524286,node510240x524286,node346400x524286,by simp⟩

theorem node513152x524286 : directEndpoint [8,3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-155584 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node349312x524286 : directEndpoint [8,3,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (179520 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2097146 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1867008 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],-1843072),([8,3,2,2,1,1,1,1],-155584),([8,3,2,2,2,2],179520)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x524286,node513152x524286,node349312x524286,by simp⟩

theorem node517248x524286 : directEndpoint [8,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node468096x524286 : directEndpoint [8,3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (837760 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040960x2097146 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2178176 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],-1496000),([8,3,2,2,1,1,1,1],-155584),([8,3,3,1,1,1,1,1],0),([8,3,3,3,1,1],837760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x524286,node513152x524286,node517248x524286,node468096x524286,by simp⟩

theorem node337024x524286 : directEndpoint [8,3,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (693056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1385600x2097146 : directEndpoint [8,3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1172864 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],-848640),([8,3,2,2,2,2],179520),([8,3,3,3,1,1],837760),([8,3,3,3,2],693056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x524286,node349312x524286,node468096x524286,node337024x524286,by simp⟩

theorem node7677056x8388586 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7623616 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],2405568),([8,3,2,2,2,2,1,1],-1867008),([8,3,3,3,1,1,1,1],-2178176),([8,3,3,3,2,2],-1172864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2097146,node1922176x2097146,node2040960x2097146,node1385600x2097146,by simp⟩

theorem node516640x524286 : directEndpoint [6,4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-837760 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node518176x524286 : directEndpoint [6,6,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-179520 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node493600x524286 : directEndpoint [6,6,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (848640 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2066464x2097146 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1172864 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-693056),([6,4,4,1,1,1,1,1],-837760),([6,6,2,1,1,1,1,1],-179520),([6,6,4,1,1,1],848640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524286,node516640x524286,node518176x524286,node493600x524286,by simp⟩

theorem node518272x524286 : directEndpoint [8,4,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (155584 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node493696x524286 : directEndpoint [8,4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1496000 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2066560x2097146 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2178176 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],-837760),([8,3,3,1,1,1,1,1],0),([8,4,2,1,1,1,1,1],155584),([8,4,4,1,1,1],1496000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x524286,node517248x524286,node518272x524286,node493696x524286,by simp⟩

theorem node499840x524286 : directEndpoint [8,6,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1843072 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2097146 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1867008 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],-179520),([8,4,2,1,1,1,1,1],155584),([8,6,2,1,1,1],1843072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x524286,node518272x524286,node499840x524286,by simp⟩

theorem node401536x524286 : directEndpoint [8,6,4,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1782144 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1974400x2097146 : directEndpoint [8,6,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2405568 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],848640),([8,4,4,1,1,1],1496000),([8,6,2,1,1,1],1843072),([8,6,4,1],1782144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x524286,node493696x524286,node499840x524286,node401536x524286,by simp⟩

theorem node8265856x8388586 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7623616 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],-1172864),([8,4,4,1,1,1,1,1],-2178176),([8,6,2,1,1,1,1,1],-1867008),([8,6,4,1,1,1],2405568)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2097146,node2066560x2097146,node2072704x2097146,node1974400x2097146,by simp⟩

theorem node1345568x2097146 : directEndpoint [6,6,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1089088 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1345664x2097146 : directEndpoint [8,4,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (707200 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1187968x2097146 : directEndpoint [8,6,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3649152 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5382272x8388586 : directEndpoint [8,6,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (5445440 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],1089088),([8,4,4,3,2],707200),([8,6,4,3],3649152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2097146,node1345664x2097146,node1187968x2097146,by simp⟩

theorem node122822784x134217384 : directEndpoint [8,6,4,3,2,2,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4356352 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-5445440),([8,3,3,3,2,2,1,1],7623616),([8,6,4,1,1,1,1,1],-7623616),([8,6,4,3,2],5445440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8388586,node7677056x8388586,node8265856x8388586,node5382272x8388586,by simp⟩

theorem pass134217384 : sourceCheck [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134217384]
  decide +kernel

theorem node32328x32766 : directEndpoint [4,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12012 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29256x32766 : directEndpoint [4,3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-9152 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node127560x131066 : directEndpoint [4,3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (17940 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-20800),([4,3,3,1,1,1,1,1],-12012),([4,3,3,3,1,1],-9152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32766,node32328x32766,node29256x32766,by simp⟩

theorem node86600x131066 : directEndpoint [4,3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12584 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node479816x524266 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-59904 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],29380),([4,3,3,3,1,1,1,1],17940),([4,3,3,3,2,2],12584)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131066,node127560x131066,node86600x131066,by simp⟩

theorem node30856x32766 : directEndpoint [4,4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2860 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129160x131066 : directEndpoint [4,4,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3640 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-12012),([4,4,2,1,1,1,1,1],-11232),([4,4,4,1,1,1],-2860)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32766,node32392x32766,node30856x32766,by simp⟩

theorem node116872x131066 : directEndpoint [4,4,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6292 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node510088x524266 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20592 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],17940),([4,4,4,1,1,1,1,1],3640),([4,4,4,3,1,1],6292)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x131066,node129160x131066,node116872x131066,by simp⟩

theorem node84104x131066 : directEndpoint [4,4,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (5148 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346248x524266 : directEndpoint [4,4,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-13728 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],12584),([4,4,4,3,1,1],6292),([4,4,4,3,2],5148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x131066,node116872x131066,node84104x131066,by simp⟩

theorem node1919112x2097066 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (94224 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-59904),([4,4,4,3,1,1,1,1],-20592),([4,4,4,3,2,2],-13728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524266,node510088x524266,node346248x524266,by simp⟩

theorem node123408x131066 : directEndpoint [5,5,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2288 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x524266 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7280 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],3640),([5,5,2,1,1,1,1,1],-5928),([5,5,4,1,1,1],-2288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131066,node129552x131066,node123408x131066,by simp⟩

theorem node74256x131066 : directEndpoint [5,5,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (5148 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node467472x524266 : directEndpoint [5,5,4,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-13728 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],6292),([5,5,4,1,1,1],-2288),([5,5,4,3],5148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x131066,node123408x131066,node74256x131066,by simp⟩

theorem node2040336x2097066 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27040 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],-20592),([5,5,4,1,1,1,1,1],-7280),([5,5,4,3,1,1],-13728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x524266,node516624x524266,node467472x524266,by simp⟩

theorem node336400x524266 : directEndpoint [5,5,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1384976x2097066 : directEndpoint [5,5,4,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27456 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],-13728),([5,5,4,3,1,1],-13728),([5,5,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x524266,node467472x524266,node336400x524266,by simp⟩

theorem node7676432x8388266 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-148720 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],94224),([5,5,4,3,1,1,1,1],27040),([5,5,4,3,2,2],27456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2097066,node2040336x2097066,node1384976x2097066,by simp⟩

theorem node31008x32766 : directEndpoint [6,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129312x131066 : directEndpoint [6,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11000 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-12012),([6,2,2,1,1,1,1,1],-5940),([6,3,1,1,1,1,1,1],-4928),([6,3,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32766,node32416x32766,node32544x32766,node31008x32766,by simp⟩

theorem node18720x32766 : directEndpoint [6,3,3,3] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2860 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node117024x131066 : directEndpoint [6,3,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7800 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],-9152),([6,3,2,2,1,1],-4212),([6,3,3,1,1,1],0),([6,3,3,3],2860)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32766,node29984x32766,node31008x32766,node18720x32766,by simp⟩

theorem node510240x524266 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (26400 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],17940),([6,3,2,2,1,1,1,1],-11660),([6,3,3,1,1,1,1,1],-11000),([6,3,3,3,1,1],-7800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x131066,node128288x131066,node129312x131066,node117024x131066,by simp⟩

theorem node84256x131066 : directEndpoint [6,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2288 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346400x524266 : directEndpoint [6,3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (22464 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],12584),([6,3,2,2,2,2],-4368),([6,3,3,3,1,1],-7800),([6,3,3,3,2],-2288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x131066,node87328x131066,node117024x131066,node84256x131066,by simp⟩

theorem node1919264x2097066 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-154176 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-59904),([6,3,2,2,2,2,1,1],45408),([6,3,3,3,1,1,1,1],26400),([6,3,3,3,2,2],22464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524266,node480544x524266,node510240x524266,node346400x524266,by simp⟩

theorem node25728x32766 : directEndpoint [8,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12012 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124032x131066 : directEndpoint [8,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11000 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1],0),([8,2,2,1,1,1],4928),([8,3,1,1,1,1],5940),([8,3,3,1],12012)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31008x32766,node31360x32766,node31872x32766,node25728x32766,by simp⟩

theorem node517248x524266 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],-11000),([8,2,2,1,1,1,1,1],-10868),([8,3,1,1,1,1,1,1],-10868),([8,3,3,1,1,1],-11000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x131066,node129664x131066,node130176x131066,node124032x131066,by simp⟩

theorem node74880x131066 : directEndpoint [8,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3640 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node468096x524266 : directEndpoint [8,3,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],-7800),([8,3,2,2,1,1],-21384),([8,3,3,1,1,1],-11000),([8,3,3,3],3640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x131066,node119936x131066,node124032x131066,node74880x131066,by simp⟩

theorem node2040960x2097066 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6864 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],26400),([8,3,2,2,1,1,1,1],20592),([8,3,3,1,1,1,1,1],0),([8,3,3,3,1,1],-1056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x524266,node513152x524266,node517248x524266,node468096x524266,by simp⟩

theorem node337024x524266 : directEndpoint [8,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7280 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2],-2288),([8,3,2,2,2],-5928),([8,3,3,3],3640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84256x131066,node87168x131066,node74880x131066,by simp⟩

theorem node1385600x2097066 : directEndpoint [8,3,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (19712 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],22464),([8,3,2,2,2,2],11088),([8,3,3,3,1,1],-1056),([8,3,3,3,2],7280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x524266,node349312x524266,node468096x524266,node337024x524266,by simp⟩

theorem node7677056x8388266 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-194480 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],-154176),([8,3,2,2,2,2,1,1],13728),([8,3,3,3,1,1,1,1],6864),([8,3,3,3,2,2],19712)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2097066,node1922176x2097066,node2040960x2097066,node1385600x2097066,by simp⟩

theorem node25120x32766 : directEndpoint [6,4,4,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (9152 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123424x131066 : directEndpoint [6,4,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-7800 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-2860),([6,3,3,1,1,1],0),([6,4,2,1,1,1],4212),([6,4,4,1],9152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32766,node31008x32766,node31264x32766,node25120x32766,by simp⟩

theorem node516640x524266 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1056 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],3640),([6,3,3,1,1,1,1,1],-11000),([6,4,2,1,1,1,1,1],-21384),([6,4,4,1,1,1],-7800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131066,node129312x131066,node129568x131066,node123424x131066,by simp⟩

theorem node100384x131066 : directEndpoint [6,6,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12584 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node493600x524266 : directEndpoint [6,6,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-22464 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],-2288),([6,4,4,1,1,1],-7800),([6,6,2,1,1,1],-4368),([6,6,4,1],12584)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x131066,node123424x131066,node124960x131066,node100384x131066,by simp⟩

theorem node2066464x2097066 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (19712 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-7280),([6,4,4,1,1,1,1,1],1056),([6,6,2,1,1,1,1,1],-11088),([6,6,4,1,1,1],-22464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524266,node516640x524266,node518176x524266,node493600x524266,by simp⟩

theorem node100480x131066 : directEndpoint [8,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (17940 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node493696x524266 : directEndpoint [8,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-26400 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],-7800),([8,3,3,1,1,1],-11000),([8,4,2,1,1,1],-11660),([8,4,4,1],17940)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x131066,node124032x131066,node125056x131066,node100480x131066,by simp⟩

theorem node2066560x2097066 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6864 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],1056),([8,3,3,1,1,1,1,1],0),([8,4,2,1,1,1,1,1],-20592),([8,4,4,1,1,1],-26400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x524266,node517248x524266,node518272x524266,node493696x524266,by simp⟩

theorem node401536x524266 : directEndpoint [8,6,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (59904 : ℤ) := by
  refine certified_endpoint [([6,6,4,1],12584),([8,4,4,1],17940),([8,6,2,1],29380)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100384x131066,node100480x131066,node106624x131066,by simp⟩

theorem node1974400x2097066 : directEndpoint [8,6,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-154176 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],-22464),([8,4,4,1,1,1],-26400),([8,6,2,1,1,1],-45408),([8,6,4,1],59904)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x524266,node493696x524266,node499840x524266,node401536x524266,by simp⟩

theorem node8265856x8388266 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (194480 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],19712),([8,4,4,1,1,1,1,1],6864),([8,6,2,1,1,1,1,1],13728),([8,6,4,1,1,1],-154176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2097066,node2066560x2097066,node2072704x2097066,node1974400x2097066,by simp⟩

theorem node74272x131066 : directEndpoint [6,4,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6292 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336416x524266 : directEndpoint [6,4,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13728 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],5148),([6,3,3,3,2],-2288),([6,4,4,3],6292)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x131066,node84256x131066,node74272x131066,by simp⟩

theorem node296992x524266 : directEndpoint [6,6,4,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13728 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],5148),([6,4,4,3],6292),([6,6,4,1],12584)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x131066,node74272x131066,node100384x131066,by simp⟩

theorem node1345568x2097066 : directEndpoint [6,6,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27456 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],0),([6,4,4,3,2],13728),([6,6,4,3],13728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524266,node336416x524266,node296992x524266,by simp⟩

theorem node297088x524266 : directEndpoint [8,4,4,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20592 : ℤ) := by
  refine certified_endpoint [([6,4,4,3],6292),([8,3,3,3],3640),([8,4,4,1],17940)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74272x131066,node74880x131066,node100480x131066,by simp⟩

theorem node1345664x2097066 : directEndpoint [8,4,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27040 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],13728),([8,3,3,3,2],7280),([8,4,4,3],20592)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x524266,node337024x524266,node297088x524266,by simp⟩

theorem node1187968x2097066 : directEndpoint [8,6,4,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (94224 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],13728),([8,4,4,3],20592),([8,6,4,1],59904)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x524266,node297088x524266,node401536x524266,by simp⟩

theorem node5382272x8388266 : directEndpoint [8,6,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (148720 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],27456),([8,4,4,3,2],27040),([8,6,4,3],94224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2097066,node1345664x2097066,node1187968x2097066,by simp⟩

theorem node122822784x134212264 : directEndpoint [8,6,4,3,2,2,1,1] [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (686400 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-148720),([8,3,3,3,2,2,1,1],-194480),([8,6,4,1,1,1,1,1],194480),([8,6,4,3,2],148720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8388266,node7677056x8388266,node8265856x8388266,node5382272x8388266,by simp⟩

theorem pass134212264 : sourceCheck [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134212264]
  decide +kernel

theorem node7752x8186 : directEndpoint [4,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32328x32746 : directEndpoint [4,3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],216),([4,3,1,1,1,1,1,1],112),([4,3,3,1,1,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8186,node8136x8186,node7752x8186,by simp⟩

theorem node4680x8186 : directEndpoint [4,3,3,3] [2,2,1,1,1,1,1,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29256x32746 : directEndpoint [4,3,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-192 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],208),([4,3,3,1,1,1],64),([4,3,3,3],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x8186,node7752x8186,node4680x8186,by simp⟩

theorem node127560x130986 : directEndpoint [4,3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (344 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-320),([4,3,3,1,1,1,1,1],-168),([4,3,3,3,1,1],-192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32746,node32328x32746,node29256x32746,by simp⟩

theorem node21064x32746 : directEndpoint [4,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (-72 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node86600x130986 : directEndpoint [4,3,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (208 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],-88),([4,3,3,3,1,1],-192),([4,3,3,3,2],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32746,node29256x32746,node21064x32746,by simp⟩

theorem node479816x523946 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-960 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],408),([4,3,3,3,1,1,1,1],344),([4,3,3,3,2,2],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130986,node127560x130986,node86600x130986,by simp⟩

theorem node6280x8186 : directEndpoint [4,4,4,1] [2,2,1,1,1,1,1,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30856x32746 : directEndpoint [4,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],64),([4,4,2,1,1,1],-56),([4,4,4,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8186,node7816x8186,node6280x8186,by simp⟩

theorem node129160x130986 : directEndpoint [4,4,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-168),([4,4,2,1,1,1,1,1],0),([4,4,4,1,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32746,node32392x32746,node30856x32746,by simp⟩

theorem node18568x32746 : directEndpoint [4,4,4,3] [2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node116872x130986 : directEndpoint [4,4,4,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],-192),([4,4,4,1,1,1],-168),([4,4,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32746,node30856x32746,node18568x32746,by simp⟩

theorem node510088x523946 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],344),([4,4,4,1,1,1,1,1],336),([4,4,4,3,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x130986,node129160x130986,node116872x130986,by simp⟩

theorem node84104x130986 : directEndpoint [4,4,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-72),([4,4,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32746,node18568x32746,by simp⟩

theorem node346248x523946 : directEndpoint [4,4,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],208),([4,4,4,3,1,1],24),([4,4,4,3,2],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x130986,node116872x130986,node84104x130986,by simp⟩

theorem node1919112x2095786 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-960),([4,4,4,3,1,1,1,1],-32),([4,4,4,3,2,2],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523946,node510088x523946,node346248x523946,by simp⟩

theorem node25104x32746 : directEndpoint [5,5,4,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (72 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123408x130986 : directEndpoint [5,5,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-352 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-168),([5,5,2,1,1,1],-448),([5,5,4,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32746,node31248x32746,node25104x32746,by simp⟩

theorem node516624x523946 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1120 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],336),([5,5,2,1,1,1,1,1],1104),([5,5,4,1,1,1],-352)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x130986,node129552x130986,node123408x130986,by simp⟩

theorem node74256x130986 : directEndpoint [5,5,4,3] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],0),([5,5,4,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32746,node25104x32746,by simp⟩

theorem node467472x523946 : directEndpoint [5,5,4,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],24),([5,5,4,1,1,1],-352),([5,5,4,3],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x130986,node123408x130986,node74256x130986,by simp⟩

theorem node2040336x2095786 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1600 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],-32),([5,5,4,1,1,1,1,1],1120),([5,5,4,3,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x523946,node516624x523946,node467472x523946,by simp⟩

theorem node336400x523946 : directEndpoint [5,5,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],72),([5,5,4,3],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x130986,node74256x130986,by simp⟩

theorem node1384976x2095786 : directEndpoint [5,5,4,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (608 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],-160),([5,5,4,3,1,1],-448),([5,5,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x523946,node467472x523946,node336400x523946,by simp⟩

theorem node7676432x8383146 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-3360 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],1152),([5,5,4,3,1,1,1,1],1600),([5,5,4,3,2,2],608)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2095786,node2040336x2095786,node1384976x2095786,by simp⟩

theorem node6432x8186 : directEndpoint [6,3,3,1] [2,2,1,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31008x32746 : directEndpoint [6,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],64),([6,2,2,1,1,1],-384),([6,3,1,1,1,1],-384),([6,3,3,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8186,node7840x8186,node7968x8186,node6432x8186,by simp⟩

theorem node129312x130986 : directEndpoint [6,3,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-368 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-168),([6,2,2,1,1,1,1,1],648),([6,3,1,1,1,1,1,1],448),([6,3,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32746,node32416x32746,node32544x32746,node31008x32746,by simp⟩

theorem node18720x32746 : directEndpoint [6,3,3,3] [2,2,2,1,1,1,1,1,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],48),([6,3,2,2],-56),([6,3,3,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4680x8186,node5408x8186,node6432x8186,by simp⟩

theorem node117024x130986 : directEndpoint [6,3,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],-192),([6,3,2,2,1,1],648),([6,3,3,1,1,1],0),([6,3,3,3],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32746,node29984x32746,node31008x32746,node18720x32746,by simp⟩

theorem node510240x523946 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2400 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],344),([6,3,2,2,1,1,1,1],-1416),([6,3,3,1,1,1,1,1],-368),([6,3,3,3,1,1],-1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x130986,node128288x130986,node129312x130986,node117024x130986,by simp⟩

theorem node84256x130986 : directEndpoint [6,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-352 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-72),([6,3,2,2,2],448),([6,3,3,3],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32746,node21792x32746,node18720x32746,by simp⟩

theorem node346400x523946 : directEndpoint [6,3,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],208),([6,3,2,2,2,2],-288),([6,3,3,3,1,1],-1008),([6,3,3,3,2],-352)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x130986,node87328x130986,node117024x130986,node84256x130986,by simp⟩

theorem node1919264x2095786 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-6624 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-960),([6,3,2,2,2,2,1,1],2112),([6,3,3,3,1,1,1,1],2400),([6,3,3,3,2,2],1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523946,node480544x523946,node510240x523946,node346400x523946,by simp⟩

theorem node25728x32746 : directEndpoint [8,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],64),([8,2,2,1],112),([8,3,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6432x8186,node6784x8186,node7296x8186,by simp⟩

theorem node124032x130986 : directEndpoint [8,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-368 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1],0),([8,2,2,1,1,1],-448),([8,3,1,1,1,1],-648),([8,3,3,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31008x32746,node31360x32746,node31872x32746,node25728x32746,by simp⟩

theorem node517248x523946 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],-368),([8,2,2,1,1,1,1,1],1096),([8,3,1,1,1,1,1,1],1096),([8,3,3,1,1,1],-368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x130986,node129664x130986,node130176x130986,node124032x130986,by simp⟩

theorem node74880x130986 : directEndpoint [8,3,3,3] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],168),([8,3,2,2],0),([8,3,3,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18720x32746,node21632x32746,node25728x32746,by simp⟩

theorem node468096x523946 : directEndpoint [8,3,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-3008 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],-1008),([8,3,2,2,1,1],1296),([8,3,3,1,1,1],-368),([8,3,3,3],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x130986,node119936x130986,node124032x130986,node74880x130986,by simp⟩

theorem node2040960x2095786 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (9216 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],2400),([8,3,2,2,1,1,1,1],-3808),([8,3,3,1,1,1,1,1],0),([8,3,3,3,1,1],-3008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x523946,node513152x523946,node517248x523946,node468096x523946,by simp⟩

theorem node337024x523946 : directEndpoint [8,3,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1120 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2],-352),([8,3,2,2,2],1104),([8,3,3,3],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84256x130986,node87168x130986,node74880x130986,by simp⟩

theorem node1385600x2095786 : directEndpoint [8,3,3,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3520 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],1152),([8,3,2,2,2,2],-480),([8,3,3,3,1,1],-3008),([8,3,3,3,2],-1120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x523946,node349312x523946,node468096x523946,node337024x523946,by simp⟩

theorem node7677056x8383146 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-25760 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],-6624),([8,3,2,2,2,2,1,1],6400),([8,3,3,3,1,1,1,1],9216),([8,3,3,3,2,2],3520)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2095786,node1922176x2095786,node2040960x2095786,node1385600x2095786,by simp⟩

theorem node25120x32746 : directEndpoint [6,4,4,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([4,4,4,1],48),([6,3,3,1],64),([6,4,2,1],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6280x8186,node6432x8186,node6688x8186,by simp⟩

theorem node123424x130986 : directEndpoint [6,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-168),([6,3,3,1,1,1],0),([6,4,2,1,1,1],-648),([6,4,4,1],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32746,node31008x32746,node31264x32746,node25120x32746,by simp⟩

theorem node516640x523946 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3008 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],336),([6,3,3,1,1,1,1,1],-368),([6,4,2,1,1,1,1,1],1296),([6,4,4,1,1,1],-1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x130986,node129312x130986,node129568x130986,node123424x130986,by simp⟩

theorem node100384x130986 : directEndpoint [6,6,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (208 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],72),([6,4,4,1],192),([6,6,2,1],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32746,node25120x32746,node26656x32746,by simp⟩

theorem node493600x523946 : directEndpoint [6,6,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1152 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],-352),([6,4,4,1,1,1],-1008),([6,6,2,1,1,1],-288),([6,6,4,1],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x130986,node123424x130986,node124960x130986,node100384x130986,by simp⟩

theorem node2066464x2095786 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3520 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],1120),([6,4,4,1,1,1,1,1],3008),([6,6,2,1,1,1,1,1],480),([6,6,4,1,1,1],-1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x523946,node516640x523946,node518176x523946,node493600x523946,by simp⟩

theorem node100480x130986 : directEndpoint [8,4,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (344 : ℤ) := by
  refine certified_endpoint [([6,4,4,1],192),([8,3,3,1],168),([8,4,2,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25120x32746,node25728x32746,node26752x32746,by simp⟩

theorem node493696x523946 : directEndpoint [8,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2400 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],-1008),([8,3,3,1,1,1],-368),([8,4,2,1,1,1],-1416),([8,4,4,1],344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x130986,node124032x130986,node125056x130986,node100480x130986,by simp⟩

theorem node2066560x2095786 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (9216 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],3008),([8,3,3,1,1,1,1,1],0),([8,4,2,1,1,1,1,1],3808),([8,4,4,1,1,1],-2400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x523946,node517248x523946,node518272x523946,node493696x523946,by simp⟩

theorem node401536x523946 : directEndpoint [8,6,4,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([6,6,4,1],208),([8,4,4,1],344),([8,6,2,1],408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100384x130986,node100480x130986,node106624x130986,by simp⟩

theorem node1974400x2095786 : directEndpoint [8,6,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-6624 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],-1152),([8,4,4,1,1,1],-2400),([8,6,2,1,1,1],-2112),([8,6,4,1],960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x523946,node493696x523946,node499840x523946,node401536x523946,by simp⟩

theorem node8265856x8383146 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (25760 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],3520),([8,4,4,1,1,1,1,1],9216),([8,6,2,1,1,1,1,1],6400),([8,6,4,1,1,1],-6624)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2095786,node2066560x2095786,node2072704x2095786,node1974400x2095786,by simp⟩

theorem node74272x130986 : directEndpoint [6,4,4,3] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],0),([6,3,3,3],168),([6,4,4,1],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32746,node18720x32746,node25120x32746,by simp⟩

theorem node336416x523946 : directEndpoint [6,4,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],72),([6,3,3,3,2],-352),([6,4,4,3],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x130986,node84256x130986,node74272x130986,by simp⟩

theorem node296992x523946 : directEndpoint [6,6,4,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],72),([6,4,4,3],24),([6,6,4,1],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x130986,node74272x130986,node100384x130986,by simp⟩

theorem node1345568x2095786 : directEndpoint [6,6,4,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (608 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],0),([6,4,4,3,2],448),([6,6,4,3],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x523946,node336416x523946,node296992x523946,by simp⟩

theorem node297088x523946 : directEndpoint [8,4,4,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (32 : ℤ) := by
  refine certified_endpoint [([6,4,4,3],24),([8,3,3,3],336),([8,4,4,1],344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74272x130986,node74880x130986,node100480x130986,by simp⟩

theorem node1345664x2095786 : directEndpoint [8,4,4,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1600 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],448),([8,3,3,3,2],-1120),([8,4,4,3],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x523946,node337024x523946,node297088x523946,by simp⟩

theorem node1187968x2095786 : directEndpoint [8,6,4,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],160),([8,4,4,3],32),([8,6,4,1],960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x523946,node297088x523946,node401536x523946,by simp⟩

theorem node5382272x8383146 : directEndpoint [8,6,4,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3360 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],608),([8,4,4,3,2],1600),([8,6,4,3],1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2095786,node1345664x2095786,node1187968x2095786,by simp⟩

theorem node122822784x134130344 : directEndpoint [8,6,4,3,2,2,1,1] [4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (58240 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-3360),([8,3,3,3,2,2,1,1],-25760),([8,6,4,1,1,1,1,1],25760),([8,6,4,3,2],3360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8383146,node7677056x8383146,node8265856x8383146,node5382272x8383146,by simp⟩

theorem pass134130344 : sourceCheck [4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134130344]
  decide +kernel

theorem node7752x8106 : directEndpoint [4,3,3,1,1,1] [2,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32328x32426 : directEndpoint [4,3,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],-36),([4,3,1,1,1,1,1,1],8),([4,3,3,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8106,node8136x8106,node7752x8106,by simp⟩

theorem node4680x8106 : directEndpoint [4,3,3,3] [2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29256x32426 : directEndpoint [4,3,3,3,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],-8),([4,3,3,1,1,1],-16),([4,3,3,3],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x8106,node7752x8106,node4680x8106,by simp⟩

theorem node127560x129706 : directEndpoint [4,3,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],0),([4,3,3,1,1,1,1,1],60),([4,3,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32426,node32328x32426,node29256x32426,by simp⟩

theorem node21064x32426 : directEndpoint [4,3,3,3,2] [2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node86600x129706 : directEndpoint [4,3,3,3,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],20),([4,3,3,3,1,1],0),([4,3,3,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32426,node29256x32426,node21064x32426,by simp⟩

theorem node479816x518826 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-20),([4,3,3,3,1,1,1,1],60),([4,3,3,3,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129706,node127560x129706,node86600x129706,by simp⟩

theorem node6280x8106 : directEndpoint [4,4,4,1] [2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30856x32426 : directEndpoint [4,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],-16),([4,4,2,1,1,1],36),([4,4,4,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8106,node7816x8106,node6280x8106,by simp⟩

theorem node129160x129706 : directEndpoint [4,4,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],60),([4,4,2,1,1,1,1,1],-96),([4,4,4,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32426,node32392x32426,node30856x32426,by simp⟩

theorem node18568x32426 : directEndpoint [4,4,4,3] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node116872x129706 : directEndpoint [4,4,4,3,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],0),([4,4,4,1,1,1],60),([4,4,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32426,node30856x32426,node18568x32426,by simp⟩

theorem node510088x518826 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],60),([4,4,4,1,1,1,1,1],-216),([4,4,4,3,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x129706,node129160x129706,node116872x129706,by simp⟩

theorem node84104x129706 : directEndpoint [4,4,4,3,2] [2,2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-20),([4,4,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32426,node18568x32426,by simp⟩

theorem node346248x518826 : directEndpoint [4,4,4,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-40),([4,4,4,3,1,1],60),([4,4,4,3,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x129706,node116872x129706,node84104x129706,by simp⟩

theorem node1919112x2075306 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([4,4,4,3,1,1,1,1],-336),([4,4,4,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x518826,node510088x518826,node346248x518826,by simp⟩

theorem node25104x32426 : directEndpoint [5,5,4,1] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123408x129706 : directEndpoint [5,5,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],60),([5,5,2,1,1,1],-64),([5,5,4,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32426,node31248x32426,node25104x32426,by simp⟩

theorem node516624x518826 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-216),([5,5,2,1,1,1,1,1],200),([5,5,4,1,1,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x129706,node129552x129706,node123408x129706,by simp⟩

theorem node74256x129706 : directEndpoint [5,5,4,3] [2,2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],0),([5,5,4,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32426,node25104x32426,by simp⟩

theorem node467472x518826 : directEndpoint [5,5,4,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],60),([5,5,4,1,1,1],-144),([5,5,4,3],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x129706,node123408x129706,node74256x129706,by simp⟩

theorem node2040336x2075306 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (1120 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],-336),([5,5,4,1,1,1,1,1],560),([5,5,4,3,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x518826,node516624x518826,node467472x518826,by simp⟩

theorem node336400x518826 : directEndpoint [5,5,4,3,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],20),([5,5,4,3],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x129706,node74256x129706,by simp⟩

theorem node1384976x2075306 : directEndpoint [5,5,4,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],0),([5,5,4,3,1,1],-224),([5,5,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x518826,node467472x518826,node336400x518826,by simp⟩

theorem node7676432x8301226 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],336),([5,5,4,3,1,1,1,1],1120),([5,5,4,3,2,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2075306,node2040336x2075306,node1384976x2075306,by simp⟩

theorem node6432x8106 : directEndpoint [6,3,3,1] [2,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31008x32426 : directEndpoint [6,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],-16),([6,2,2,1,1,1],16),([6,3,1,1,1,1],16),([6,3,3,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8106,node7840x8106,node7968x8106,node6432x8106,by simp⟩

theorem node129312x129706 : directEndpoint [6,3,3,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],60),([6,2,2,1,1,1,1,1],-60),([6,3,1,1,1,1,1,1],0),([6,3,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32426,node32416x32426,node32544x32426,node31008x32426,by simp⟩

theorem node18720x32426 : directEndpoint [6,3,3,3] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],-8),([6,3,2,2],36),([6,3,3,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4680x8106,node5408x8106,node6432x8106,by simp⟩

theorem node117024x129706 : directEndpoint [6,3,3,3,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],0),([6,3,2,2,1,1],-60),([6,3,3,1,1,1],0),([6,3,3,3],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32426,node29984x32426,node31008x32426,node18720x32426,by simp⟩

theorem node510240x518826 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],60),([6,3,2,2,1,1,1,1],60),([6,3,3,1,1,1,1,1],120),([6,3,3,3,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x129706,node128288x129706,node129312x129706,node117024x129706,by simp⟩

theorem node84256x129706 : directEndpoint [6,3,3,3,2] [2,2,2,2,2,2,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-20),([6,3,2,2,2],64),([6,3,3,3],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32426,node21792x32426,node18720x32426,by simp⟩

theorem node346400x518826 : directEndpoint [6,3,3,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-40),([6,3,2,2,2,2],144),([6,3,3,3,1,1],120),([6,3,3,3,2],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x129706,node87328x129706,node117024x129706,node84256x129706,by simp⟩

theorem node1919264x2075306 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([6,3,2,2,2,2,1,1],-224),([6,3,3,3,1,1,1,1],0),([6,3,3,3,2,2],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x518826,node480544x518826,node510240x518826,node346400x518826,by simp⟩

theorem node25728x32426 : directEndpoint [8,3,3,1] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],-16),([8,2,2,1],8),([8,3,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6432x8106,node6784x8106,node7296x8106,by simp⟩

theorem node124032x129706 : directEndpoint [8,3,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1],0),([8,2,2,1,1,1],0),([8,3,1,1,1,1],60),([8,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31008x32426,node31360x32426,node31872x32426,node25728x32426,by simp⟩

theorem node517248x518826 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],120),([8,2,2,1,1,1,1,1],-60),([8,3,1,1,1,1,1,1],-60),([8,3,3,1,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x129706,node129664x129706,node130176x129706,node124032x129706,by simp⟩

theorem node74880x129706 : directEndpoint [8,3,3,3] [2,2,2,2,2,2,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],-60),([8,3,2,2],96),([8,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18720x32426,node21632x32426,node25728x32426,by simp⟩

theorem node468096x518826 : directEndpoint [8,3,3,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],120),([8,3,2,2,1,1],-216),([8,3,3,1,1,1],120),([8,3,3,3],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x129706,node119936x129706,node124032x129706,node74880x129706,by simp⟩

theorem node2040960x2075306 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],0),([8,3,2,2,1,1,1,1],336),([8,3,3,1,1,1,1,1],0),([8,3,3,3,1,1],672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x518826,node513152x518826,node517248x518826,node468096x518826,by simp⟩

theorem node337024x518826 : directEndpoint [8,3,3,3,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2],-144),([8,3,2,2,2],200),([8,3,3,3],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84256x129706,node87168x129706,node74880x129706,by simp⟩

theorem node1385600x2075306 : directEndpoint [8,3,3,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-2240 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],-448),([8,3,2,2,2,2],560),([8,3,3,3,1,1],672),([8,3,3,3,2],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x518826,node349312x518826,node468096x518826,node337024x518826,by simp⟩

theorem node7677056x8301226 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (5040 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],672),([8,3,2,2,2,2,1,1],-1120),([8,3,3,3,1,1,1,1],-1008),([8,3,3,3,2,2],-2240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2075306,node1922176x2075306,node2040960x2075306,node1385600x2075306,by simp⟩

theorem node25120x32426 : directEndpoint [6,4,4,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,1],-8),([6,3,3,1],-16),([6,4,2,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6280x8106,node6432x8106,node6688x8106,by simp⟩

theorem node123424x129706 : directEndpoint [6,4,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],60),([6,3,3,1,1,1],0),([6,4,2,1,1,1],60),([6,4,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32426,node31008x32426,node31264x32426,node25120x32426,by simp⟩

theorem node516640x518826 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-672 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-216),([6,3,3,1,1,1,1,1],120),([6,4,2,1,1,1,1,1],-216),([6,4,4,1,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x129706,node129312x129706,node129568x129706,node123424x129706,by simp⟩

theorem node100384x129706 : directEndpoint [6,6,4,1] [2,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],20),([6,4,4,1],0),([6,6,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32426,node25120x32426,node26656x32426,by simp⟩

theorem node493600x518826 : directEndpoint [6,6,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],-144),([6,4,4,1,1,1],120),([6,6,2,1,1,1],144),([6,6,4,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x129706,node123424x129706,node124960x129706,node100384x129706,by simp⟩

theorem node2066464x2075306 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-2240 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],560),([6,4,4,1,1,1,1,1],-672),([6,6,2,1,1,1,1,1],-560),([6,6,4,1,1,1],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x518826,node516640x518826,node518176x518826,node493600x518826,by simp⟩

theorem node100480x129706 : directEndpoint [8,4,4,1] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([6,4,4,1],0),([8,3,3,1],-60),([8,4,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25120x32426,node25728x32426,node26752x32426,by simp⟩

theorem node493696x518826 : directEndpoint [8,4,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],120),([8,3,3,1,1,1],120),([8,4,2,1,1,1],60),([8,4,4,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x129706,node124032x129706,node125056x129706,node100480x129706,by simp⟩

theorem node2066560x2075306 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],-672),([8,3,3,1,1,1,1,1],0),([8,4,2,1,1,1,1,1],-336),([8,4,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x518826,node517248x518826,node518272x518826,node493696x518826,by simp⟩

theorem node401536x518826 : directEndpoint [8,6,4,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,6,4,1],-40),([8,4,4,1],60),([8,6,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100384x129706,node100480x129706,node106624x129706,by simp⟩

theorem node1974400x2075306 : directEndpoint [8,6,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],448),([8,4,4,1,1,1],0),([8,6,2,1,1,1],224),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x518826,node493696x518826,node499840x518826,node401536x518826,by simp⟩

theorem node8265856x8301226 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-5040 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],-2240),([8,4,4,1,1,1,1,1],-1008),([8,6,2,1,1,1,1,1],-1120),([8,6,4,1,1,1],672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2075306,node2066560x2075306,node2072704x2075306,node1974400x2075306,by simp⟩

theorem node74272x129706 : directEndpoint [6,4,4,3] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],0),([6,3,3,3],-60),([6,4,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32426,node18720x32426,node25120x32426,by simp⟩

theorem node336416x518826 : directEndpoint [6,4,4,3,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],20),([6,3,3,3,2],-144),([6,4,4,3],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x129706,node84256x129706,node74272x129706,by simp⟩

theorem node296992x518826 : directEndpoint [6,6,4,3] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],20),([6,4,4,3],60),([6,6,4,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x129706,node74272x129706,node100384x129706,by simp⟩

theorem node1345568x2075306 : directEndpoint [6,6,4,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],0),([6,4,4,3,2],224),([6,6,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x518826,node336416x518826,node296992x518826,by simp⟩

theorem node297088x518826 : directEndpoint [8,4,4,3] [2,2,2,2,2,2,2,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([6,4,4,3],60),([8,3,3,3],-216),([8,4,4,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74272x129706,node74880x129706,node100480x129706,by simp⟩

theorem node1345664x2075306 : directEndpoint [8,4,4,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (1120 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],224),([8,3,3,3,2],-560),([8,4,4,3],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x518826,node337024x518826,node297088x518826,by simp⟩

theorem node1187968x2075306 : directEndpoint [8,6,4,3] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],0),([8,4,4,3],336),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x518826,node297088x518826,node401536x518826,by simp⟩

theorem node5382272x8301226 : directEndpoint [8,6,4,3,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],224),([8,4,4,3,2],1120),([8,6,4,3],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2075306,node1345664x2075306,node1187968x2075306,by simp⟩

theorem node122822784x132819624 : directEndpoint [8,6,4,3,2,2,1,1] [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-6720 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-1680),([8,3,3,3,2,2,1,1],5040),([8,6,4,1,1,1,1,1],-5040),([8,6,4,3,2],1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8301226,node7677056x8301226,node8265856x8301226,node5382272x8301226,by simp⟩

theorem pass132819624 : sourceCheck [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819624]
  decide +kernel

#print axioms pass132819624
end
end KiwiLean.S0047.FiniteAtlas27
