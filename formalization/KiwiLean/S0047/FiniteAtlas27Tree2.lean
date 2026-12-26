import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree1

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node32072x32762 : directEndpoint [4,3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (3400 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21832x32762 : directEndpoint [4,3,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1430 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x131050 : directEndpoint [4,3,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-4830 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],3400),([4,3,2,2,2,2],1430)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32762,node21832x32762,by simp⟩

theorem node8104x8190 : directEndpoint [4,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1242 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x8190 : directEndpoint [4,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-980 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7752x8190 : directEndpoint [4,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32328x32762 : directEndpoint [4,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1582 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],-1242),([4,3,1,1,1,1,1,1],-980),([4,3,3,1,1,1],-1320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8190,node8136x8190,node7752x8190,by simp⟩

theorem node29256x32762 : directEndpoint [4,3,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node127560x131050 : directEndpoint [4,3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3050 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],3400),([4,3,3,1,1,1,1,1],1582),([4,3,3,3,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32762,node32328x32762,node29256x32762,by simp⟩

theorem node21064x32762 : directEndpoint [4,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (858 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node86600x131050 : directEndpoint [4,3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1804 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],1430),([4,3,3,3,1,1],1232),([4,3,3,3,2],858)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32762,node29256x32762,node21064x32762,by simp⟩

theorem node479816x524202 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (9684 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-4830),([4,3,3,3,1,1,1,1],-3050),([4,3,3,3,2,2],-1804)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131050,node127560x131050,node86600x131050,by simp⟩

theorem node8100x8190 : directEndpoint [3,3,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7816x8190 : directEndpoint [4,4,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1078 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32392x32762 : directEndpoint [4,4,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (936 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-1100),([4,2,2,1,1,1,1,1],-1242),([4,4,2,1,1,1],-1078)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8190,node8104x8190,node7816x8190,by simp⟩

theorem node30856x32762 : directEndpoint [4,4,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (110 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129160x131050 : directEndpoint [4,4,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],1582),([4,4,2,1,1,1,1,1],936),([4,4,4,1,1,1],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32762,node32392x32762,node30856x32762,by simp⟩

theorem node18568x32762 : directEndpoint [4,4,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (264 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node116872x131050 : directEndpoint [4,4,4,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1386 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],1232),([4,4,4,1,1,1],110),([4,4,4,3],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32762,node30856x32762,node18568x32762,by simp⟩

theorem node510088x524202 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3680 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],-3050),([4,4,4,1,1,1,1,1],-756),([4,4,4,3,1,1],-1386)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x131050,node129160x131050,node116872x131050,by simp⟩

theorem node84104x131050 : directEndpoint [4,4,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-594 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346248x524202 : directEndpoint [4,4,4,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2596 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-1804),([4,4,4,3,1,1],-1386),([4,4,4,3,2],-594)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x131050,node116872x131050,node84104x131050,by simp⟩

theorem node1919112x2096810 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-15960 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],9684),([4,4,4,3,1,1,1,1],3680),([4,4,4,3,2,2],2596)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524202,node510088x524202,node346248x524202,by simp⟩

theorem node32400x32762 : directEndpoint [5,3,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31248x32762 : directEndpoint [5,5,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x131050 : directEndpoint [5,5,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (516 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],936),([5,3,2,1,1,1,1,1],220),([5,5,2,1,1,1],-1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32762,node32400x32762,node31248x32762,by simp⟩

theorem node25104x32762 : directEndpoint [5,5,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (858 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123408x131050 : directEndpoint [5,5,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2200 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],110),([5,5,2,1,1,1],-1232),([5,5,4,1],858)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32762,node31248x32762,node25104x32762,by simp⟩

theorem node516624x524202 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3472 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-756),([5,5,2,1,1,1,1,1],516),([5,5,4,1,1,1],-2200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131050,node129552x131050,node123408x131050,by simp⟩

theorem node74256x131050 : directEndpoint [5,5,4,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (594 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node467472x524202 : directEndpoint [5,5,4,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1408 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],-1386),([5,5,4,1,1,1],-2200),([5,5,4,3],594)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x131050,node123408x131050,node74256x131050,by simp⟩

theorem node2040336x2096810 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1200 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],3680),([5,5,4,1,1,1,1,1],3472),([5,5,4,3,1,1],-1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x524202,node516624x524202,node467472x524202,by simp⟩

theorem node336400x524202 : directEndpoint [5,5,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1188 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],-594),([5,5,4,3],594)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x131050,node74256x131050,by simp⟩

theorem node1384976x2096810 : directEndpoint [5,5,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],2596),([5,5,4,3,1,1],-1408),([5,5,4,3,2],1188)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x524202,node467472x524202,node336400x524202,by simp⟩

theorem node7676432x8387242 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (14760 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-15960),([5,5,4,3,1,1,1,1],1200),([5,5,4,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2096810,node2040336x2096810,node1384976x2096810,by simp⟩

theorem node8160x8190 : directEndpoint [6,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-132 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7968x8190 : directEndpoint [6,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32544x32762 : directEndpoint [6,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1232 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-980),([6,1,1,1,1,1,1,1],-132),([6,3,1,1,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8190,node8160x8190,node7968x8190,by simp⟩

theorem node29984x32762 : directEndpoint [6,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3618 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node128288x131050 : directEndpoint [6,3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (8250 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],3400),([6,3,1,1,1,1,1,1],-1232),([6,3,2,2,1,1],-3618)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32762,node32544x32762,node29984x32762,by simp⟩

theorem node21792x32762 : directEndpoint [6,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87328x131050 : directEndpoint [6,3,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3816 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],1430),([6,3,2,2,1,1],-3618),([6,3,2,2,2],-1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32762,node29984x32762,node21792x32762,by simp⟩

theorem node480544x524202 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-16896 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-4830),([6,3,2,2,1,1,1,1],8250),([6,3,2,2,2,2],3816)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131050,node128288x131050,node87328x131050,by simp⟩

theorem node7840x8190 : directEndpoint [6,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32416x32762 : directEndpoint [6,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-990 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],-1242),([6,1,1,1,1,1,1,1],-132),([6,2,2,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8190,node8160x8190,node7840x8190,by simp⟩

theorem node6432x8190 : directEndpoint [6,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (1320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31008x32762 : directEndpoint [6,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2400 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],-1320),([6,2,2,1,1,1],-120),([6,3,1,1,1,1],120),([6,3,3,1],1320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8190,node7840x8190,node7968x8190,node6432x8190,by simp⟩

theorem node129312x131050 : directEndpoint [6,3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3740 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],1582),([6,2,2,1,1,1,1,1],-990),([6,3,1,1,1,1,1,1],-1232),([6,3,3,1,1,1],-2400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32762,node32416x32762,node32544x32762,node31008x32762,by simp⟩

theorem node18720x32762 : directEndpoint [6,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (110 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node117024x131050 : directEndpoint [6,3,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2340 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],1232),([6,3,2,2,1,1],-3618),([6,3,3,1,1,1],-2400),([6,3,3,3],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32762,node29984x32762,node31008x32762,node18720x32762,by simp⟩

theorem node510240x524202 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-9900 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],-3050),([6,3,2,2,1,1,1,1],8250),([6,3,3,1,1,1,1,1],3740),([6,3,3,3,1,1],2340)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x131050,node128288x131050,node129312x131050,node117024x131050,by simp⟩

theorem node84256x131050 : directEndpoint [6,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2200 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],858),([6,3,2,2,2],-1232),([6,3,3,3],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32762,node21792x32762,node18720x32762,by simp⟩

theorem node346400x524202 : directEndpoint [6,3,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-5760 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-1804),([6,3,2,2,2,2],3816),([6,3,3,3,1,1],2340),([6,3,3,3,2],2200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x131050,node87328x131050,node117024x131050,node84256x131050,by simp⟩

theorem node1919264x2096810 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (42240 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],9684),([6,3,2,2,2,2,1,1],-16896),([6,3,3,3,1,1,1,1],-9900),([6,3,3,3,2,2],-5760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524202,node480544x524202,node510240x524202,node346400x524202,by simp⟩

theorem node31264x32762 : directEndpoint [6,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3618 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129568x131050 : directEndpoint [6,4,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3564 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],936),([6,2,2,1,1,1,1,1],-990),([6,4,2,1,1,1],-3618)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32762,node32416x32762,node31264x32762,by simp⟩

theorem node25120x32762 : directEndpoint [6,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123424x131050 : directEndpoint [6,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2340 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],110),([6,3,3,1,1,1],-2400),([6,4,2,1,1,1],-3618),([6,4,4,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32762,node31008x32762,node31264x32762,node25120x32762,by simp⟩

theorem node516640x524202 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1408 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-756),([6,3,3,1,1,1,1,1],3740),([6,4,2,1,1,1,1,1],3564),([6,4,4,1,1,1],-2340)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131050,node129312x131050,node129568x131050,node123424x131050,by simp⟩

theorem node74272x131050 : directEndpoint [6,4,4,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1386 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],264),([6,3,3,3],110),([6,4,4,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32762,node18720x32762,node25120x32762,by simp⟩

theorem node467488x524202 : directEndpoint [6,4,4,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-7452 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],-1386),([6,3,3,3,1,1],2340),([6,4,4,1,1,1],-2340),([6,4,4,3],1386)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x131050,node117024x131050,node123424x131050,node74272x131050,by simp⟩

theorem node2040352x2096810 : directEndpoint [6,4,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (22440 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],3680),([6,3,3,3,1,1,1,1],-9900),([6,4,4,1,1,1,1,1],1408),([6,4,4,3,1,1],-7452)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x524202,node510240x524202,node516640x524202,node467488x524202,by simp⟩

theorem node336416x524202 : directEndpoint [6,4,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1408 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],-594),([6,3,3,3,2],2200),([6,4,4,3],1386)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x131050,node84256x131050,node74272x131050,by simp⟩

theorem node1384992x2096810 : directEndpoint [6,4,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (14400 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],2596),([6,3,3,3,2,2],-5760),([6,4,4,3,1,1],-7452),([6,4,4,3,2],-1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x524202,node346400x524202,node467488x524202,node336416x524202,by simp⟩

theorem node7676448x8387242 : directEndpoint [6,4,4,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-95040 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-15960),([6,3,3,3,2,2,1,1],42240),([6,4,4,3,1,1,1,1],22440),([6,4,4,3,2,2],14400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2096810,node1919264x2096810,node2040352x2096810,node1384992x2096810,by simp⟩

theorem node26656x32762 : directEndpoint [6,6,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1430 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124960x131050 : directEndpoint [6,6,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3816 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1],-1232),([6,4,2,1,1,1],-3618),([6,6,2,1],1430)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31248x32762,node31264x32762,node26656x32762,by simp⟩

theorem node518176x524202 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (6864 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],516),([6,4,2,1,1,1,1,1],3564),([6,6,2,1,1,1],-3816)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131050,node129568x131050,node124960x131050,by simp⟩

theorem node100384x131050 : directEndpoint [6,6,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1804 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],858),([6,4,4,1],1232),([6,6,2,1],1430)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32762,node25120x32762,node26656x32762,by simp⟩

theorem node493600x524202 : directEndpoint [6,6,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-5760 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],-2200),([6,4,4,1,1,1],-2340),([6,6,2,1,1,1],-3816),([6,6,4,1],1804)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x131050,node123424x131050,node124960x131050,node100384x131050,by simp⟩

theorem node2066464x2096810 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (10560 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],3472),([6,4,4,1,1,1,1,1],1408),([6,6,2,1,1,1,1,1],6864),([6,6,4,1,1,1],-5760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524202,node516640x524202,node518176x524202,node493600x524202,by simp⟩

theorem node296992x524202 : directEndpoint [6,6,4,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2596 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],594),([6,4,4,3],1386),([6,6,4,1],1804)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x131050,node74272x131050,node100384x131050,by simp⟩

theorem node1869856x2096810 : directEndpoint [6,6,4,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-14400 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1],-1408),([6,4,4,3,1,1],-7452),([6,6,4,1,1,1],-5760),([6,6,4,3],2596)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467472x524202,node467488x524202,node493600x524202,node296992x524202,by simp⟩

theorem node8161312x8387242 : directEndpoint [6,6,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (46200 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1,1,1],1200),([6,4,4,3,1,1,1,1],22440),([6,6,4,1,1,1,1,1],10560),([6,6,4,3,1,1],-14400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040336x2096810,node2040352x2096810,node2066464x2096810,node1869856x2096810,by simp⟩

theorem node1345568x2096810 : directEndpoint [6,6,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],1188),([6,4,4,3,2],-1408),([6,6,4,3],2596)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524202,node336416x524202,node296992x524202,by simp⟩

theorem node5539872x8387242 : directEndpoint [6,6,4,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (28800 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2],0),([6,4,4,3,2,2],14400),([6,6,4,3,1,1],-14400),([6,6,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384976x2096810,node1384992x2096810,node1869856x2096810,node1345568x2096810,by simp⟩

theorem node30705696x33548970 : directEndpoint [6,6,4,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-184800 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],14760),([6,4,4,3,2,2,1,1],-95040),([6,6,4,3,1,1,1,1],46200),([6,6,4,3,2,2],28800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8387242,node7676448x8387242,node8161312x8387242,node5539872x8387242,by simp⟩

theorem node32640x32762 : directEndpoint [8,1,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-264 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31872x32762 : directEndpoint [8,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-990 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x131050 : directEndpoint [8,3,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-506 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1,1,1],-1232),([8,1,1,1,1,1,1,1],-264),([8,3,1,1,1,1],-990)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32544x32762,node32640x32762,node31872x32762,by simp⟩

theorem node21632x32762 : directEndpoint [8,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (936 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node119936x131050 : directEndpoint [8,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1],-3618),([8,3,1,1,1,1],-990),([8,3,2,2],936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29984x32762,node31872x32762,node21632x32762,by simp⟩

theorem node513152x524202 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (12320 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],8250),([8,3,1,1,1,1,1,1],-506),([8,3,2,2,1,1],-3564)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x131050,node130176x131050,node119936x131050,by simp⟩

theorem node29824x32762 : directEndpoint [8,3,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x131050 : directEndpoint [8,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-516 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2],-1232),([8,3,2,1,1],220),([8,3,2,2],936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21792x32762,node29824x32762,node21632x32762,by simp⟩

theorem node349312x524202 : directEndpoint [8,3,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (6864 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],3816),([8,3,2,2,1,1],-3564),([8,3,2,2,2],-516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x131050,node119936x131050,node87168x131050,by simp⟩

theorem node1922176x2096810 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-36080 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],-16896),([8,3,2,2,1,1,1,1],12320),([8,3,2,2,2,2],6864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x524202,node513152x524202,node349312x524202,by simp⟩

theorem node31360x32762 : directEndpoint [8,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x131050 : directEndpoint [8,2,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (506 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1,1,1],-990),([8,1,1,1,1,1,1,1],-264),([8,2,2,1,1,1],-1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32416x32762,node32640x32762,node31360x32762,by simp⟩

theorem node25728x32762 : directEndpoint [8,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1582 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124032x131050 : directEndpoint [8,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3740 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1],-2400),([8,2,2,1,1,1],-1232),([8,3,1,1,1,1],-990),([8,3,3,1],1582)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31008x32762,node31360x32762,node31872x32762,node25728x32762,by simp⟩

theorem node517248x524202 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (6468 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],3740),([8,2,2,1,1,1,1,1],506),([8,3,1,1,1,1,1,1],-506),([8,3,3,1,1,1],-3740)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x131050,node129664x131050,node130176x131050,node124032x131050,by simp⟩

theorem node74880x131050 : directEndpoint [8,3,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (756 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],110),([8,3,2,2],936),([8,3,3,1],1582)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18720x32762,node21632x32762,node25728x32762,by simp⟩

theorem node468096x524202 : directEndpoint [8,3,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1408 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],2340),([8,3,2,2,1,1],-3564),([8,3,3,1,1,1],-3740),([8,3,3,3],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x131050,node119936x131050,node124032x131050,node74880x131050,by simp⟩

theorem node2040960x2096810 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-17160 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],-9900),([8,3,2,2,1,1,1,1],12320),([8,3,3,1,1,1,1,1],6468),([8,3,3,3,1,1],1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x524202,node513152x524202,node517248x524202,node468096x524202,by simp⟩

theorem node337024x524202 : directEndpoint [8,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3472 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2],2200),([8,3,2,2,2],-516),([8,3,3,3],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84256x131050,node87168x131050,node74880x131050,by simp⟩

theorem node1385600x2096810 : directEndpoint [8,3,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-10560 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],-5760),([8,3,2,2,2,2],6864),([8,3,3,3,1,1],1408),([8,3,3,3,2],3472)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x524202,node349312x524202,node468096x524202,node337024x524202,by simp⟩

theorem node7677056x8387242 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (106040 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],42240),([8,3,2,2,2,2,1,1],-36080),([8,3,3,3,1,1,1,1],-17160),([8,3,3,3,2,2],-10560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2096810,node1922176x2096810,node2040960x2096810,node1385600x2096810,by simp⟩

theorem node26752x32762 : directEndpoint [8,4,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (3400 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node125056x131050 : directEndpoint [8,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-8250 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1],-3618),([8,2,2,1,1,1],-1232),([8,4,2,1],3400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31264x32762,node31360x32762,node26752x32762,by simp⟩

theorem node518272x524202 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (12320 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],3564),([8,2,2,1,1,1,1,1],506),([8,4,2,1,1,1],-8250)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x131050,node129664x131050,node125056x131050,by simp⟩

theorem node100480x131050 : directEndpoint [8,4,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3050 : ℤ) := by
  refine certified_endpoint [([6,4,4,1],1232),([8,3,3,1],1582),([8,4,2,1],3400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25120x32762,node25728x32762,node26752x32762,by simp⟩

theorem node493696x524202 : directEndpoint [8,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-9900 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],-2340),([8,3,3,1,1,1],-3740),([8,4,2,1,1,1],-8250),([8,4,4,1],3050)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x131050,node124032x131050,node125056x131050,node100480x131050,by simp⟩

theorem node2066560x2096810 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (17160 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],1408),([8,3,3,1,1,1,1,1],6468),([8,4,2,1,1,1,1,1],12320),([8,4,4,1,1,1],-9900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x524202,node517248x524202,node518272x524202,node493696x524202,by simp⟩

theorem node297088x524202 : directEndpoint [8,4,4,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3680 : ℤ) := by
  refine certified_endpoint [([6,4,4,3],1386),([8,3,3,3],756),([8,4,4,1],3050)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74272x131050,node74880x131050,node100480x131050,by simp⟩

theorem node1869952x2096810 : directEndpoint [8,4,4,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-22440 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1],-7452),([8,3,3,3,1,1],1408),([8,4,4,1,1,1],-9900),([8,4,4,3],3680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467488x524202,node468096x524202,node493696x524202,node297088x524202,by simp⟩

theorem node8161408x8387242 : directEndpoint [8,4,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (79200 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1,1,1],22440),([8,3,3,3,1,1,1,1],-17160),([8,4,4,1,1,1,1,1],17160),([8,4,4,3,1,1],-22440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040352x2096810,node2040960x2096810,node2066560x2096810,node1869952x2096810,by simp⟩

theorem node1345664x2096810 : directEndpoint [8,4,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],-1408),([8,3,3,3,2],3472),([8,4,4,3],3680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x524202,node337024x524202,node297088x524202,by simp⟩

theorem node5539968x8387242 : directEndpoint [8,4,4,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (46200 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2],14400),([8,3,3,3,2,2],-10560),([8,4,4,3,1,1],-22440),([8,4,4,3,2],-1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384992x2096810,node1385600x2096810,node1869952x2096810,node1345664x2096810,by simp⟩

theorem node30705792x33548970 : directEndpoint [8,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-326480 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2,1,1],-95040),([8,3,3,3,2,2,1,1],106040),([8,4,4,3,1,1,1,1],79200),([8,4,4,3,2,2],46200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676448x8387242,node7677056x8387242,node8161408x8387242,node5539968x8387242,by simp⟩

theorem node106624x131050 : directEndpoint [8,6,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (4830 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node499840x524202 : directEndpoint [8,6,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-16896 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1],-3816),([8,4,2,1,1,1],-8250),([8,6,2,1],4830)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124960x131050,node125056x131050,node106624x131050,by simp⟩

theorem node2072704x2096810 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (36080 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],6864),([8,4,2,1,1,1,1,1],12320),([8,6,2,1,1,1],-16896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x524202,node518272x524202,node499840x524202,by simp⟩

theorem node401536x524202 : directEndpoint [8,6,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (9684 : ℤ) := by
  refine certified_endpoint [([6,6,4,1],1804),([8,4,4,1],3050),([8,6,2,1],4830)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100384x131050,node100480x131050,node106624x131050,by simp⟩

theorem node1974400x2096810 : directEndpoint [8,6,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-42240 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],-5760),([8,4,4,1,1,1],-9900),([8,6,2,1,1,1],-16896),([8,6,4,1],9684)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x524202,node493696x524202,node499840x524202,node401536x524202,by simp⟩

theorem node8265856x8387242 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (106040 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],10560),([8,4,4,1,1,1,1,1],17160),([8,6,2,1,1,1,1,1],36080),([8,6,4,1,1,1],-42240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2096810,node2066560x2096810,node2072704x2096810,node1974400x2096810,by simp⟩

theorem node1187968x2096810 : directEndpoint [8,6,4,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (15960 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],2596),([8,4,4,3],3680),([8,6,4,1],9684)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x524202,node297088x524202,node401536x524202,by simp⟩

theorem node7479424x8387242 : directEndpoint [8,6,4,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-95040 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1],-14400),([8,4,4,3,1,1],-22440),([8,6,4,1,1,1],-42240),([8,6,4,3],15960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1869856x2096810,node1869952x2096810,node1974400x2096810,node1187968x2096810,by simp⟩

theorem node32645248x33548970 : directEndpoint [8,6,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (326480 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1,1,1],46200),([8,4,4,3,1,1,1,1],79200),([8,6,4,1,1,1,1,1],106040),([8,6,4,3,1,1],-95040)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8161312x8387242,node8161408x8387242,node8265856x8387242,node7479424x8387242,by simp⟩

theorem node5382272x8387242 : directEndpoint [8,6,4,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (14760 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],0),([8,4,4,3,2],-1200),([8,6,4,3],15960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2096810,node1345664x2096810,node1187968x2096810,by simp⟩

theorem node22159488x33548970 : directEndpoint [8,6,4,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (184800 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2],28800),([8,4,4,3,2,2],46200),([8,6,4,3,1,1],-95040),([8,6,4,3,2],14760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5539872x8387242,node5539968x8387242,node7479424x8387242,node5382272x8387242,by simp⟩

theorem node122822784x134195882 : directEndpoint [8,6,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1022560 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2,1,1],-184800),([8,4,4,3,2,2,1,1],-326480),([8,6,4,3,1,1,1,1],326480),([8,6,4,3,2,2],184800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30705696x33548970,node30705792x33548970,node32645248x33548970,node22159488x33548970,by simp⟩

theorem pass134195882 : sourceCheck [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195882]
  decide +kernel

#print axioms pass134195882
end
end KiwiLean.S0047.FiniteAtlas27
