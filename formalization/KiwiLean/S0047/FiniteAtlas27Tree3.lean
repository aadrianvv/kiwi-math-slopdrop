import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree2

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node8136x8170 : directEndpoint [4,3,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7496x8170 : directEndpoint [4,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32072x32682 : directEndpoint [4,3,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],28),([4,3,2,2,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8170,node7496x8170,by simp⟩

theorem node21832x32682 : directEndpoint [4,3,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x130730 : directEndpoint [4,3,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-40),([4,3,2,2,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32682,node21832x32682,by simp⟩

theorem node2026x2042 : directEndpoint [2,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x2042 : directEndpoint [4,1,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1960x2042 : directEndpoint [4,2,2,1,1,1] [2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8104x8170 : directEndpoint [4,2,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (18 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],26),([4,1,1,1,1,1,1,1],8),([4,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2042,node2040x2042,node1960x2042,by simp⟩

theorem node7752x8170 : directEndpoint [4,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32328x32682 : directEndpoint [4,3,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],18),([4,3,1,1,1,1,1,1],28),([4,3,3,1,1,1],-32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8170,node8136x8170,node7752x8170,by simp⟩

theorem node4680x8170 : directEndpoint [4,3,3,3] [2,2,2,1,1,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29256x32682 : directEndpoint [4,3,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],12),([4,3,3,1,1,1],-32),([4,3,3,3],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x8170,node7752x8170,node4680x8170,by simp⟩

theorem node127560x130730 : directEndpoint [4,3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (130 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-40),([4,3,3,1,1,1,1,1],42),([4,3,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32682,node32328x32682,node29256x32682,by simp⟩

theorem node21064x32682 : directEndpoint [4,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node86600x130730 : directEndpoint [4,3,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],10),([4,3,3,3,1,1],-48),([4,3,3,3,2],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32682,node29256x32682,node21064x32682,by simp⟩

theorem node479816x522922 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],30),([4,3,3,3,1,1,1,1],130),([4,3,3,3,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130730,node127560x130730,node86600x130730,by simp⟩

theorem node8100x8170 : directEndpoint [3,3,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7816x8170 : directEndpoint [4,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32392x32682 : directEndpoint [4,4,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-60),([4,2,2,1,1,1,1,1],18),([4,4,2,1,1,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8170,node8104x8170,node7816x8170,by simp⟩

theorem node6280x8170 : directEndpoint [4,4,4,1] [2,2,2,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30856x32682 : directEndpoint [4,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],-32),([4,4,2,1,1,1],-42),([4,4,4,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8170,node7816x8170,node6280x8170,by simp⟩

theorem node129160x130730 : directEndpoint [4,4,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],42),([4,4,2,1,1,1,1,1],120),([4,4,4,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32682,node32392x32682,node30856x32682,by simp⟩

theorem node18568x32682 : directEndpoint [4,4,4,3] [2,2,2,2,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node116872x130730 : directEndpoint [4,4,4,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],-48),([4,4,4,1,1,1],-6),([4,4,4,3],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32682,node30856x32682,node18568x32682,by simp⟩

theorem node510088x522922 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],130),([4,4,4,1,1,1,1,1],84),([4,4,4,3,1,1],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x130730,node129160x130730,node116872x130730,by simp⟩

theorem node84104x130730 : directEndpoint [4,4,4,3,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-18),([4,4,4,3],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32682,node18568x32682,by simp⟩

theorem node346248x522922 : directEndpoint [4,4,4,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],20),([4,4,4,3,1,1],50),([4,4,4,3,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x130730,node116872x130730,node84104x130730,by simp⟩

theorem node1919112x2091690 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-180),([4,4,4,3,1,1,1,1],-96),([4,4,4,3,2,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x522922,node510088x522922,node346248x522922,by simp⟩

theorem node7824x8170 : directEndpoint [5,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32682 : directEndpoint [5,3,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-60),([5,3,2,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8170,node7824x8170,by simp⟩

theorem node6672x8170 : directEndpoint [5,5,2,1] [2,2,2,1,1,1,1,1,1,1] = (-22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31248x32682 : directEndpoint [5,5,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],-42),([5,3,2,1,1,1],48),([5,5,2,1],-22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x8170,node7824x8170,node6672x8170,by simp⟩

theorem node129552x130730 : directEndpoint [5,5,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-340 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],120),([5,3,2,1,1,1,1,1],-108),([5,5,2,1,1,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32682,node32400x32682,node31248x32682,by simp⟩

theorem node25104x32682 : directEndpoint [5,5,4,1] [2,2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123408x130730 : directEndpoint [5,5,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (136 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-6),([5,5,2,1,1,1],112),([5,5,4,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32682,node31248x32682,node25104x32682,by simp⟩

theorem node516624x522922 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],84),([5,5,2,1,1,1,1,1],-340),([5,5,4,1,1,1],136)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x130730,node129552x130730,node123408x130730,by simp⟩

theorem node74256x130730 : directEndpoint [5,5,4,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],-8),([5,5,4,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32682,node25104x32682,by simp⟩

theorem node467472x522922 : directEndpoint [5,5,4,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],50),([5,5,4,1,1,1],136),([5,5,4,3],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x130730,node123408x130730,node74256x130730,by simp⟩

theorem node2040336x2091690 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],-96),([5,5,4,1,1,1,1,1],-560),([5,5,4,3,1,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x522922,node516624x522922,node467472x522922,by simp⟩

theorem node336400x522922 : directEndpoint [5,5,4,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],10),([5,5,4,3],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x130730,node74256x130730,by simp⟩

theorem node1384976x2091690 : directEndpoint [5,5,4,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],-60),([5,5,4,3,1,1],96),([5,5,4,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x522922,node467472x522922,node336400x522922,by simp⟩

theorem node7676432x8366762 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],336),([5,5,4,3,1,1,1,1],-560),([5,5,4,3,2,2],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2091690,node2040336x2091690,node1384976x2091690,by simp⟩

theorem node8160x8170 : directEndpoint [6,1,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7968x8170 : directEndpoint [6,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32544x32682 : directEndpoint [6,3,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],28),([6,1,1,1,1,1,1,1],36),([6,3,1,1,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8170,node8160x8170,node7968x8170,by simp⟩

theorem node5408x8170 : directEndpoint [6,3,2,2] [2,2,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29984x32682 : directEndpoint [6,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (18 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],12),([6,3,1,1,1,1],-48),([6,3,2,2],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x8170,node7968x8170,node5408x8170,by simp⟩

theorem node128288x130730 : directEndpoint [6,3,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-170 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-40),([6,3,1,1,1,1,1,1],112),([6,3,2,2,1,1],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32682,node32544x32682,node29984x32682,by simp⟩

theorem node21792x32682 : directEndpoint [6,3,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87328x130730 : directEndpoint [6,3,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (104 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],10),([6,3,2,2,1,1],18),([6,3,2,2,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32682,node29984x32682,node21792x32682,by simp⟩

theorem node480544x522922 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],30),([6,3,2,2,1,1,1,1],-170),([6,3,2,2,2,2],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130730,node128288x130730,node87328x130730,by simp⟩

theorem node7840x8170 : directEndpoint [6,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32416x32682 : directEndpoint [6,2,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-66 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],18),([6,1,1,1,1,1,1,1],36),([6,2,2,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8170,node8160x8170,node7840x8170,by simp⟩

theorem node6432x8170 : directEndpoint [6,3,3,1] [2,2,2,1,1,1,1,1,1,1] = (32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31008x32682 : directEndpoint [6,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],-32),([6,2,2,1,1,1],48),([6,3,1,1,1,1],-48),([6,3,3,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x8170,node7840x8170,node7968x8170,node6432x8170,by simp⟩

theorem node129312x130730 : directEndpoint [6,3,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (380 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],42),([6,2,2,1,1,1,1,1],-66),([6,3,1,1,1,1,1,1],112),([6,3,3,1,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32682,node32416x32682,node32544x32682,node31008x32682,by simp⟩

theorem node18720x32682 : directEndpoint [6,3,3,3] [2,2,2,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],4),([6,3,2,2],42),([6,3,3,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4680x8170,node5408x8170,node6432x8170,by simp⟩

theorem node117024x130730 : directEndpoint [6,3,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-220 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],-48),([6,3,2,2,1,1],18),([6,3,3,1,1,1],-160),([6,3,3,3],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x32682,node29984x32682,node31008x32682,node18720x32682,by simp⟩

theorem node510240x522922 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (900 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],130),([6,3,2,2,1,1,1,1],-170),([6,3,3,1,1,1,1,1],380),([6,3,3,3,1,1],-220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x130730,node128288x130730,node129312x130730,node117024x130730,by simp⟩

theorem node84256x130730 : directEndpoint [6,3,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (-136 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-18),([6,3,2,2,2],112),([6,3,3,3],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32682,node21792x32682,node18720x32682,by simp⟩

theorem node346400x522922 : directEndpoint [6,3,3,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],20),([6,3,2,2,2,2],104),([6,3,3,3,1,1],-220),([6,3,3,3,2],-136)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x130730,node87328x130730,node117024x130730,node84256x130730,by simp⟩

theorem node1919264x2091690 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-180),([6,3,2,2,2,2,1,1],96),([6,3,3,3,1,1,1,1],900),([6,3,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x522922,node480544x522922,node510240x522922,node346400x522922,by simp⟩

theorem node6688x8170 : directEndpoint [6,4,2,1] [2,2,2,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31264x32682 : directEndpoint [6,4,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (18 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],-42),([6,2,2,1,1,1],48),([6,4,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x8170,node7840x8170,node6688x8170,by simp⟩

theorem node129568x130730 : directEndpoint [6,4,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],120),([6,2,2,1,1,1,1,1],-66),([6,4,2,1,1,1],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32682,node32416x32682,node31264x32682,by simp⟩

theorem node25120x32682 : directEndpoint [6,4,4,1] [2,2,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([4,4,4,1],-4),([6,3,3,1],32),([6,4,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6280x8170,node6432x8170,node6688x8170,by simp⟩

theorem node123424x130730 : directEndpoint [6,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (220 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-6),([6,3,3,1,1,1],-160),([6,4,2,1,1,1],18),([6,4,4,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x32682,node31008x32682,node31264x32682,node25120x32682,by simp⟩

theorem node516640x522922 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],84),([6,3,3,1,1,1,1,1],380),([6,4,2,1,1,1,1,1],36),([6,4,4,1,1,1],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x130730,node129312x130730,node129568x130730,node123424x130730,by simp⟩

theorem node74272x130730 : directEndpoint [6,4,4,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],-8),([6,3,3,3],-6),([6,4,4,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x32682,node18720x32682,node25120x32682,by simp⟩

theorem node467488x522922 : directEndpoint [6,4,4,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],50),([6,3,3,3,1,1],-220),([6,4,4,1,1,1],220),([6,4,4,3],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x130730,node117024x130730,node123424x130730,node74272x130730,by simp⟩

theorem node2040352x2091690 : directEndpoint [6,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],-96),([6,3,3,3,1,1,1,1],900),([6,4,4,1,1,1,1,1],-480),([6,4,4,3,1,1],540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x522922,node510240x522922,node516640x522922,node467488x522922,by simp⟩

theorem node336416x522922 : directEndpoint [6,4,4,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],10),([6,3,3,3,2],-136),([6,4,4,3],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x130730,node84256x130730,node74272x130730,by simp⟩

theorem node1384992x2091690 : directEndpoint [6,4,4,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],-60),([6,3,3,3,2,2],0),([6,4,4,3,1,1],540),([6,4,4,3,2],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x522922,node346400x522922,node467488x522922,node336416x522922,by simp⟩

theorem node7676448x8366762 : directEndpoint [6,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (4032 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],336),([6,3,3,3,2,2,1,1],-1176),([6,4,4,3,1,1,1,1],-2016),([6,4,4,3,2,2],-504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2091690,node1919264x2091690,node2040352x2091690,node1384992x2091690,by simp⟩

theorem node26656x32682 : directEndpoint [6,6,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124960x130730 : directEndpoint [6,6,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-104 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1],112),([6,4,2,1,1,1],18),([6,6,2,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31248x32682,node31264x32682,node26656x32682,by simp⟩

theorem node518176x522922 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-340),([6,4,2,1,1,1,1,1],36),([6,6,2,1,1,1],-104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130730,node129568x130730,node124960x130730,by simp⟩

theorem node100384x130730 : directEndpoint [6,6,4,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],-18),([6,4,4,1],-48),([6,6,2,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32682,node25120x32682,node26656x32682,by simp⟩

theorem node493600x522922 : directEndpoint [6,6,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],136),([6,4,4,1,1,1],220),([6,6,2,1,1,1],-104),([6,6,4,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x130730,node123424x130730,node124960x130730,node100384x130730,by simp⟩

theorem node2066464x2091690 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-560),([6,4,4,1,1,1,1,1],-480),([6,6,2,1,1,1,1,1],480),([6,6,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x522922,node516640x522922,node518176x522922,node493600x522922,by simp⟩

theorem node296992x522922 : directEndpoint [6,6,4,3] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],-10),([6,4,4,3],-50),([6,6,4,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x130730,node74272x130730,node100384x130730,by simp⟩

theorem node1869856x2091690 : directEndpoint [6,6,4,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1],96),([6,4,4,3,1,1],540),([6,6,4,1,1,1],0),([6,6,4,3],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467472x522922,node467488x522922,node493600x522922,node296992x522922,by simp⟩

theorem node8161312x8366762 : directEndpoint [6,6,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1400 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1,1,1],-560),([6,4,4,3,1,1,1,1],-2016),([6,6,4,1,1,1,1,1],560),([6,6,4,3,1,1],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040336x2091690,node2040352x2091690,node2066464x2091690,node1869856x2091690,by simp⟩

theorem node1345568x2091690 : directEndpoint [6,6,4,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-20),([6,4,4,3,2],96),([6,6,4,3],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x522922,node336416x522922,node296992x522922,by simp⟩

theorem node5539872x8366762 : directEndpoint [6,6,4,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-896 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2],-56),([6,4,4,3,2,2],-504),([6,6,4,3,1,1],504),([6,6,4,3,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384976x2091690,node1384992x2091690,node1869856x2091690,node1345568x2091690,by simp⟩

theorem node30705696x33467050 : directEndpoint [6,6,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (6048 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],280),([6,4,4,3,2,2,1,1],4032),([6,6,4,3,1,1,1,1],-1400),([6,6,4,3,2,2],-896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8366762,node7676448x8366762,node8161312x8366762,node5539872x8366762,by simp⟩

theorem node8064x8170 : directEndpoint [8,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x32682 : directEndpoint [8,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([6,1,1,1,1,1,1,1],36),([8,1,1,1,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8160x8170,node8064x8170,by simp⟩

theorem node7296x8170 : directEndpoint [8,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31872x32682 : directEndpoint [8,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-66 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1],-48),([8,1,1,1,1,1],-36),([8,3,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7968x8170,node8064x8170,node7296x8170,by simp⟩

theorem node130176x130730 : directEndpoint [8,3,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (250 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1,1,1],112),([8,1,1,1,1,1,1,1],72),([8,3,1,1,1,1],-66)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32544x32682,node32640x32682,node31872x32682,by simp⟩

theorem node21632x32682 : directEndpoint [8,3,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node119936x130730 : directEndpoint [8,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1],18),([8,3,1,1,1,1],-66),([8,3,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29984x32682,node31872x32682,node21632x32682,by simp⟩

theorem node513152x522922 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],-170),([8,3,1,1,1,1,1,1],250),([8,3,2,2,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x130730,node130176x130730,node119936x130730,by simp⟩

theorem node29824x32682 : directEndpoint [8,3,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130730 : directEndpoint [8,3,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (340 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2],112),([8,3,2,1,1],-108),([8,3,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21792x32682,node29824x32682,node21632x32682,by simp⟩

theorem node349312x522922 : directEndpoint [8,3,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],104),([8,3,2,2,1,1],-36),([8,3,2,2,2],340)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x130730,node119936x130730,node87168x130730,by simp⟩

theorem node1922176x2091690 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],96),([8,3,2,2,1,1,1,1],-384),([8,3,2,2,2,2],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x522922,node513152x522922,node349312x522922,by simp⟩

theorem node6784x8170 : directEndpoint [8,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31360x32682 : directEndpoint [8,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1],48),([8,1,1,1,1,1],-36),([8,2,2,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7840x8170,node8064x8170,node6784x8170,by simp⟩

theorem node129664x130730 : directEndpoint [8,2,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-250 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1,1,1],-66),([8,1,1,1,1,1,1,1],72),([8,2,2,1,1,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32416x32682,node32640x32682,node31360x32682,by simp⟩

theorem node25728x32682 : directEndpoint [8,3,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],32),([8,2,2,1],-28),([8,3,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6432x8170,node6784x8170,node7296x8170,by simp⟩

theorem node124032x130730 : directEndpoint [8,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-380 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1],-160),([8,2,2,1,1,1],112),([8,3,1,1,1,1],-66),([8,3,3,1],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31008x32682,node31360x32682,node31872x32682,node25728x32682,by simp⟩

theorem node517248x522922 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],380),([8,2,2,1,1,1,1,1],-250),([8,3,1,1,1,1,1,1],250),([8,3,3,1,1,1],-380)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x130730,node129664x130730,node130176x130730,node124032x130730,by simp⟩

theorem node74880x130730 : directEndpoint [8,3,3,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],-6),([8,3,2,2],120),([8,3,3,1],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18720x32682,node21632x32682,node25728x32682,by simp⟩

theorem node468096x522922 : directEndpoint [8,3,3,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],-220),([8,3,2,2,1,1],-36),([8,3,3,1,1,1],-380),([8,3,3,3],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x130730,node119936x130730,node124032x130730,node74880x130730,by simp⟩

theorem node2040960x2091690 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (3024 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],900),([8,3,2,2,1,1,1,1],-384),([8,3,3,1,1,1,1,1],1260),([8,3,3,3,1,1],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x522922,node513152x522922,node517248x522922,node468096x522922,by simp⟩

theorem node337024x522922 : directEndpoint [8,3,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2],-136),([8,3,2,2,2],340),([8,3,3,3],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84256x130730,node87168x130730,node74880x130730,by simp⟩

theorem node1385600x2091690 : directEndpoint [8,3,3,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],0),([8,3,2,2,2,2],480),([8,3,3,3,1,1],-480),([8,3,3,3,2],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x522922,node349312x522922,node468096x522922,node337024x522922,by simp⟩

theorem node7677056x8366762 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-3640 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],-1176),([8,3,2,2,2,2,1,1],0),([8,3,3,3,1,1,1,1],3024),([8,3,3,3,2,2],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2091690,node1922176x2091690,node2040960x2091690,node1385600x2091690,by simp⟩

theorem node26752x32682 : directEndpoint [8,4,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node125056x130730 : directEndpoint [8,4,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (170 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1],18),([8,2,2,1,1,1],112),([8,4,2,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31264x32682,node31360x32682,node26752x32682,by simp⟩

theorem node518272x522922 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],36),([8,2,2,1,1,1,1,1],-250),([8,4,2,1,1,1],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x130730,node129664x130730,node125056x130730,by simp⟩

theorem node100480x130730 : directEndpoint [8,4,4,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-130 : ℤ) := by
  refine certified_endpoint [([6,4,4,1],-48),([8,3,3,1],42),([8,4,2,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25120x32682,node25728x32682,node26752x32682,by simp⟩

theorem node493696x522922 : directEndpoint [8,4,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (900 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],220),([8,3,3,1,1,1],-380),([8,4,2,1,1,1],170),([8,4,4,1],-130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x130730,node124032x130730,node125056x130730,node100480x130730,by simp⟩

theorem node2066560x2091690 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-3024 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],-480),([8,3,3,1,1,1,1,1],1260),([8,4,2,1,1,1,1,1],-384),([8,4,4,1,1,1],900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x522922,node517248x522922,node518272x522922,node493696x522922,by simp⟩

theorem node297088x522922 : directEndpoint [8,4,4,3] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([6,4,4,3],-50),([8,3,3,3],-84),([8,4,4,1],-130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74272x130730,node74880x130730,node100480x130730,by simp⟩

theorem node1869952x2091690 : directEndpoint [8,4,4,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (2016 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1],540),([8,3,3,3,1,1],-480),([8,4,4,1,1,1],900),([8,4,4,3],-96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467488x522922,node468096x522922,node493696x522922,node297088x522922,by simp⟩

theorem node8161408x8366762 : directEndpoint [8,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-10080 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1,1,1],-2016),([8,3,3,3,1,1,1,1],3024),([8,4,4,1,1,1,1,1],-3024),([8,4,4,3,1,1],2016)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040352x2091690,node2040960x2091690,node2066560x2091690,node1869952x2091690,by simp⟩

theorem node1345664x2091690 : directEndpoint [8,4,4,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],96),([8,3,3,3,2],-560),([8,4,4,3],-96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x522922,node337024x522922,node297088x522922,by simp⟩

theorem node5539968x8366762 : directEndpoint [8,4,4,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1400 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2],-504),([8,3,3,3,2,2],-560),([8,4,4,3,1,1],2016),([8,4,4,3,2],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384992x2091690,node1385600x2091690,node1869952x2091690,node1345664x2091690,by simp⟩

theorem node30705792x33467050 : directEndpoint [8,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (19152 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2,1,1],4032),([8,3,3,3,2,2,1,1],-3640),([8,4,4,3,1,1,1,1],-10080),([8,4,4,3,2,2],-1400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676448x8366762,node7677056x8366762,node8161408x8366762,node5539968x8366762,by simp⟩

theorem node106624x130730 : directEndpoint [8,6,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([6,6,2,1],10),([8,4,2,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26656x32682,node26752x32682,by simp⟩

theorem node499840x522922 : directEndpoint [8,6,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1],-104),([8,4,2,1,1,1],170),([8,6,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124960x130730,node125056x130730,node106624x130730,by simp⟩

theorem node2072704x2091690 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],480),([8,4,2,1,1,1,1,1],-384),([8,6,2,1,1,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x522922,node518272x522922,node499840x522922,by simp⟩

theorem node401536x522922 : directEndpoint [8,6,4,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([6,6,4,1],-20),([8,4,4,1],-130),([8,6,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100384x130730,node100480x130730,node106624x130730,by simp⟩

theorem node1974400x2091690 : directEndpoint [8,6,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (1176 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],0),([8,4,4,1,1,1],900),([8,6,2,1,1,1],96),([8,6,4,1],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x522922,node493696x522922,node499840x522922,node401536x522922,by simp⟩

theorem node8265856x8366762 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-3640 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],560),([8,4,4,1,1,1,1,1],-3024),([8,6,2,1,1,1,1,1],0),([8,6,4,1,1,1],1176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2091690,node2066560x2091690,node2072704x2091690,node1974400x2091690,by simp⟩

theorem node1187968x2091690 : directEndpoint [8,6,4,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],-60),([8,4,4,3],-96),([8,6,4,1],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x522922,node297088x522922,node401536x522922,by simp⟩

theorem node7479424x8366762 : directEndpoint [8,6,4,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (4032 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1],504),([8,4,4,3,1,1],2016),([8,6,4,1,1,1],1176),([8,6,4,3],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1869856x2091690,node1869952x2091690,node1974400x2091690,node1187968x2091690,by simp⟩

theorem node32645248x33467050 : directEndpoint [8,6,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-19152 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1,1,1],-1400),([8,4,4,3,1,1,1,1],-10080),([8,6,4,1,1,1,1,1],-3640),([8,6,4,3,1,1],4032)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8161312x8366762,node8161408x8366762,node8265856x8366762,node7479424x8366762,by simp⟩

theorem node5382272x8366762 : directEndpoint [8,6,4,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],56),([8,4,4,3,2],560),([8,6,4,3],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2091690,node1345664x2091690,node1187968x2091690,by simp⟩

theorem node22159488x33467050 : directEndpoint [8,6,4,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-6048 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2],-896),([8,4,4,3,2,2],-1400),([8,6,4,3,1,1],4032),([8,6,4,3,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5539872x8366762,node5539968x8366762,node7479424x8366762,node5382272x8366762,by simp⟩

theorem node122822784x133868202 : directEndpoint [8,6,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (50400 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2,1,1],6048),([8,4,4,3,2,2,1,1],19152),([8,6,4,3,1,1,1,1],-19152),([8,6,4,3,2,2],-6048)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30705696x33467050,node30705792x33467050,node32645248x33467050,node22159488x33467050,by simp⟩

theorem pass133868202 : sourceCheck [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133868202]
  decide +kernel

#print axioms pass133868202
end
end KiwiLean.S0047.FiniteAtlas27
