import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree3

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node8136x7850 : directEndpoint [4,3,1,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7496x7850 : directEndpoint [4,3,2,2,1,1] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32072x31402 : directEndpoint [4,3,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-20),([4,3,2,2,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7850,node7496x7850,by simp⟩

theorem node21832x31402 : directEndpoint [4,3,2,2,2,2] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x125610 : directEndpoint [4,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],40),([4,3,2,2,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x31402,node21832x31402,by simp⟩

theorem node2026x1962 : directEndpoint [2,2,2,1,1,1,1,1] [2,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x1962 : directEndpoint [4,1,1,1,1,1,1,1] [2,2,2,2,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1960x1962 : directEndpoint [4,2,2,1,1,1] [2,2,2,2,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8104x7850 : directEndpoint [4,2,2,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],6),([4,1,1,1,1,1,1,1],-8),([4,2,2,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1962,node2040x1962,node1960x1962,by simp⟩

theorem node7752x7850 : directEndpoint [4,3,3,1,1,1] [2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32328x31402 : directEndpoint [4,3,3,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],30),([4,3,1,1,1,1,1,1],-20),([4,3,3,1,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x7850,node8136x7850,node7752x7850,by simp⟩

theorem node4680x7850 : directEndpoint [4,3,3,3] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29256x31402 : directEndpoint [4,3,3,3,1,1] [2,2,2,2,2,2,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],-20),([4,3,3,1,1,1],40),([4,3,3,3],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x7850,node7752x7850,node4680x7850,by simp⟩

theorem node127560x125610 : directEndpoint [4,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],40),([4,3,3,1,1,1,1,1],-90),([4,3,3,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x31402,node32328x31402,node29256x31402,by simp⟩

theorem node21064x31402 : directEndpoint [4,3,3,3,2] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node86600x125610 : directEndpoint [4,3,3,3,2,2] [2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],30),([4,3,3,3,1,1],80),([4,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x31402,node29256x31402,node21064x31402,by simp⟩

theorem node479816x502442 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-70),([4,3,3,3,1,1,1,1],-210),([4,3,3,3,2,2],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x125610,node127560x125610,node86600x125610,by simp⟩

theorem node8100x7850 : directEndpoint [3,3,2,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7816x7850 : directEndpoint [4,4,2,1,1,1] [2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32392x31402 : directEndpoint [4,4,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-12),([4,2,2,1,1,1,1,1],30),([4,4,2,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x7850,node8104x7850,node7816x7850,by simp⟩

theorem node6280x7850 : directEndpoint [4,4,4,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30856x31402 : directEndpoint [4,4,4,1,1,1] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],40),([4,4,2,1,1,1],-30),([4,4,4,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x7850,node7816x7850,node6280x7850,by simp⟩

theorem node129160x125610 : directEndpoint [4,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-90),([4,4,2,1,1,1,1,1],72),([4,4,4,1,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x31402,node32392x31402,node30856x31402,by simp⟩

theorem node18568x31402 : directEndpoint [4,4,4,3] [2,2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node116872x125610 : directEndpoint [4,4,4,3,1,1] [2,2,2,2,2,2,2,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],80),([4,4,4,1,1,1],-90),([4,4,4,3],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x31402,node30856x31402,node18568x31402,by simp⟩

theorem node510088x502442 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],-210),([4,4,4,1,1,1,1,1],252),([4,4,4,3,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x125610,node129160x125610,node116872x125610,by simp⟩

theorem node84104x125610 : directEndpoint [4,4,4,3,2] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-30),([4,4,4,3],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x31402,node18568x31402,by simp⟩

theorem node346248x502442 : directEndpoint [4,4,4,3,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-140),([4,4,4,3,1,1],-210),([4,4,4,3,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x125610,node116872x125610,node84104x125610,by simp⟩

theorem node1919112x2009770 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1512 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],420),([4,4,4,3,1,1,1,1],672),([4,4,4,3,2,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x502442,node510088x502442,node346248x502442,by simp⟩

theorem node7824x7850 : directEndpoint [5,3,2,1,1,1] [2,2,2,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x31402 : directEndpoint [5,3,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-12),([5,3,2,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x7850,node7824x7850,by simp⟩

theorem node6672x7850 : directEndpoint [5,5,2,1] [2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31248x31402 : directEndpoint [5,5,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],-30),([5,3,2,1,1,1],8),([5,5,2,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x7850,node7824x7850,node6672x7850,by simp⟩

theorem node129552x125610 : directEndpoint [5,5,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],72),([5,3,2,1,1,1,1,1],-20),([5,5,2,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x31402,node32400x31402,node31248x31402,by simp⟩

theorem node25104x31402 : directEndpoint [5,5,4,1] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123408x125610 : directEndpoint [5,5,4,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-90),([5,5,2,1,1,1],48),([5,5,4,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x31402,node31248x31402,node25104x31402,by simp⟩

theorem node516624x502442 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],252),([5,5,2,1,1,1,1,1],-140),([5,5,4,1,1,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x125610,node129552x125610,node123408x125610,by simp⟩

theorem node74256x125610 : directEndpoint [5,5,4,3] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],40),([5,5,4,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x31402,node25104x31402,by simp⟩

theorem node467472x502442 : directEndpoint [5,5,4,3,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],-210),([5,5,4,1,1,1],168),([5,5,4,3],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x125610,node123408x125610,node74256x125610,by simp⟩

theorem node2040336x2009770 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],672),([5,5,4,1,1,1,1,1],-560),([5,5,4,3,1,1],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x502442,node516624x502442,node467472x502442,by simp⟩

theorem node336400x502442 : directEndpoint [5,5,4,3,2] [2,2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],70),([5,5,4,3],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x125610,node74256x125610,by simp⟩

theorem node1384976x2009770 : directEndpoint [5,5,4,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],420),([5,5,4,3,1,1],448),([5,5,4,3,2],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x502442,node467472x502442,node336400x502442,by simp⟩

theorem node7676432x8039082 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (4200 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-1512),([5,5,4,3,1,1,1,1],-1680),([5,5,4,3,2,2],-1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2009770,node2040336x2009770,node1384976x2009770,by simp⟩

theorem node8160x7850 : directEndpoint [6,1,1,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7968x7850 : directEndpoint [6,3,1,1,1,1] [2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32544x31402 : directEndpoint [6,3,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-20),([6,1,1,1,1,1,1,1],-20),([6,3,1,1,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7850,node8160x7850,node7968x7850,by simp⟩

theorem node5408x7850 : directEndpoint [6,3,2,2] [2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29984x31402 : directEndpoint [6,3,2,2,1,1] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],-20),([6,3,1,1,1,1],40),([6,3,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x7850,node7968x7850,node5408x7850,by simp⟩

theorem node128288x125610 : directEndpoint [6,3,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],40),([6,3,1,1,1,1,1,1],-80),([6,3,2,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x31402,node32544x31402,node29984x31402,by simp⟩

theorem node21792x31402 : directEndpoint [6,3,2,2,2] [2,2,2,2,2,2,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87328x125610 : directEndpoint [6,3,2,2,2,2] [2,2,2,2,2,2,2,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],30),([6,3,2,2,1,1],-90),([6,3,2,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x31402,node29984x31402,node21792x31402,by simp⟩

theorem node480544x502442 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-70),([6,3,2,2,1,1,1,1],210),([6,3,2,2,2,2],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x125610,node128288x125610,node87328x125610,by simp⟩

theorem node7840x7850 : directEndpoint [6,2,2,1,1,1] [2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32416x31402 : directEndpoint [6,2,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],30),([6,1,1,1,1,1,1,1],-20),([6,2,2,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x7850,node8160x7850,node7840x7850,by simp⟩

theorem node6432x7850 : directEndpoint [6,3,3,1] [2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31008x31402 : directEndpoint [6,3,3,1,1,1] [2,2,2,2,2,2,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1],40),([6,2,2,1,1,1],-40),([6,3,1,1,1,1],40),([6,3,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7752x7850,node7840x7850,node7968x7850,node6432x7850,by simp⟩

theorem node129312x125610 : directEndpoint [6,3,3,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-90),([6,2,2,1,1,1,1,1],90),([6,3,1,1,1,1,1,1],-80),([6,3,3,1,1,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x31402,node32416x31402,node32544x31402,node31008x31402,by simp⟩

theorem node18720x31402 : directEndpoint [6,3,3,3] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],-20),([6,3,2,2],30),([6,3,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4680x7850,node5408x7850,node6432x7850,by simp⟩

theorem node117024x125610 : directEndpoint [6,3,3,3,1,1] [2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1],80),([6,3,2,2,1,1],-90),([6,3,3,1,1,1],160),([6,3,3,3],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29256x31402,node29984x31402,node31008x31402,node18720x31402,by simp⟩

theorem node510240x502442 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],-210),([6,3,2,2,1,1,1,1],210),([6,3,3,1,1,1,1,1],-420),([6,3,3,3,1,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x125610,node128288x125610,node129312x125610,node117024x125610,by simp⟩

theorem node84256x125610 : directEndpoint [6,3,3,3,2] [2,2,2,2,2,2,2,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-30),([6,3,2,2,2],48),([6,3,3,3],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x31402,node21792x31402,node18720x31402,by simp⟩

theorem node346400x502442 : directEndpoint [6,3,3,3,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (-896 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-140),([6,3,2,2,2,2],168),([6,3,3,3,1,1],420),([6,3,3,3,2],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x125610,node87328x125610,node117024x125610,node84256x125610,by simp⟩

theorem node1919264x2009770 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (3024 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],420),([6,3,2,2,2,2,1,1],-448),([6,3,3,3,1,1,1,1],-1260),([6,3,3,3,2,2],-896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x502442,node480544x502442,node510240x502442,node346400x502442,by simp⟩

theorem node6688x7850 : directEndpoint [6,4,2,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31264x31402 : directEndpoint [6,4,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],-30),([6,2,2,1,1,1],-40),([6,4,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x7850,node7840x7850,node6688x7850,by simp⟩

theorem node129568x125610 : directEndpoint [6,4,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],72),([6,2,2,1,1,1,1,1],90),([6,4,2,1,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x31402,node32416x31402,node31264x31402,by simp⟩

theorem node25120x31402 : directEndpoint [6,4,4,1] [2,2,2,2,2,2,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([4,4,4,1],20),([6,3,3,1],-40),([6,4,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6280x7850,node6432x7850,node6688x7850,by simp⟩

theorem node123424x125610 : directEndpoint [6,4,4,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1],-90),([6,3,3,1,1,1],160),([6,4,2,1,1,1],-90),([6,4,4,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30856x31402,node31008x31402,node31264x31402,node25120x31402,by simp⟩

theorem node516640x502442 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (1344 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],252),([6,3,3,1,1,1,1,1],-420),([6,4,2,1,1,1,1,1],252),([6,4,4,1,1,1],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x125610,node129312x125610,node129568x125610,node123424x125610,by simp⟩

theorem node74272x125610 : directEndpoint [6,4,4,3] [2,2,2,2,2,2,2,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,4,4,3],40),([6,3,3,3],-90),([6,4,4,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18568x31402,node18720x31402,node25120x31402,by simp⟩

theorem node467488x502442 : directEndpoint [6,4,4,3,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],-210),([6,3,3,3,1,1],420),([6,4,4,1,1,1],-420),([6,4,4,3],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x125610,node117024x125610,node123424x125610,node74272x125610,by simp⟩

theorem node2040352x2009770 : directEndpoint [6,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (4536 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],672),([6,3,3,3,1,1,1,1],-1260),([6,4,4,1,1,1,1,1],1344),([6,4,4,3,1,1],-1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x502442,node510240x502442,node516640x502442,node467488x502442,by simp⟩

theorem node336416x502442 : directEndpoint [6,4,4,3,2] [2,2,2,2,2,2,2,2,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2],70),([6,3,3,3,2],-168),([6,4,4,3],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84104x125610,node84256x125610,node74272x125610,by simp⟩

theorem node1384992x2009770 : directEndpoint [6,4,4,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (3024 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],420),([6,3,3,3,2,2],-896),([6,4,4,3,1,1],-1260),([6,4,4,3,2],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x502442,node346400x502442,node467488x502442,node336416x502442,by simp⟩

theorem node7676448x8039082 : directEndpoint [6,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-12096 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-1512),([6,3,3,3,2,2,1,1],3024),([6,4,4,3,1,1,1,1],4536),([6,4,4,3,2,2],3024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2009770,node1919264x2009770,node2040352x2009770,node1384992x2009770,by simp⟩

theorem node26656x31402 : directEndpoint [6,6,2,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124960x125610 : directEndpoint [6,6,2,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1],48),([6,4,2,1,1,1],-90),([6,6,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31248x31402,node31264x31402,node26656x31402,by simp⟩

theorem node518176x502442 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-140),([6,4,2,1,1,1,1,1],252),([6,6,2,1,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x125610,node129568x125610,node124960x125610,by simp⟩

theorem node100384x125610 : directEndpoint [6,6,4,1] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],-30),([6,4,4,1],80),([6,6,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x31402,node25120x31402,node26656x31402,by simp⟩

theorem node493600x502442 : directEndpoint [6,6,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-896 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],168),([6,4,4,1,1,1],-420),([6,6,2,1,1,1],-168),([6,6,4,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x125610,node123424x125610,node124960x125610,node100384x125610,by simp⟩

theorem node2066464x2009770 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (3360 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-560),([6,4,4,1,1,1,1,1],1344),([6,6,2,1,1,1,1,1],560),([6,6,4,1,1,1],-896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x502442,node516640x502442,node518176x502442,node493600x502442,by simp⟩

theorem node296992x502442 : directEndpoint [6,6,4,3] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],-70),([6,4,4,3],210),([6,6,4,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x125610,node74272x125610,node100384x125610,by simp⟩

theorem node1869856x2009770 : directEndpoint [6,6,4,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-3024 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1],448),([6,4,4,3,1,1],-1260),([6,6,4,1,1,1],-896),([6,6,4,3],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467472x502442,node467488x502442,node493600x502442,node296992x502442,by simp⟩

theorem node8161312x8039082 : directEndpoint [6,6,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (12600 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1,1,1],-1680),([6,4,4,3,1,1,1,1],4536),([6,6,4,1,1,1,1,1],3360),([6,6,4,3,1,1],-3024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040336x2009770,node2040352x2009770,node2066464x2009770,node1869856x2009770,by simp⟩

theorem node1345568x2009770 : directEndpoint [6,6,4,3,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-140),([6,4,4,3,2],448),([6,6,4,3],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x502442,node336416x502442,node296992x502442,by simp⟩

theorem node5539872x8039082 : directEndpoint [6,6,4,3,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (8064 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2],-1008),([6,4,4,3,2,2],3024),([6,6,4,3,1,1],-3024),([6,6,4,3,2],1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384976x2009770,node1384992x2009770,node1869856x2009770,node1345568x2009770,by simp⟩

theorem node30705696x32156330 : directEndpoint [6,6,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (-36960 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],4200),([6,4,4,3,2,2,1,1],-12096),([6,6,4,3,1,1,1,1],12600),([6,6,4,3,2,2],8064)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8039082,node7676448x8039082,node8161312x8039082,node5539872x8039082,by simp⟩

theorem node8064x7850 : directEndpoint [8,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x31402 : directEndpoint [8,1,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([6,1,1,1,1,1,1,1],-20),([8,1,1,1,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8160x7850,node8064x7850,by simp⟩

theorem node7296x7850 : directEndpoint [8,3,1,1] [2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31872x31402 : directEndpoint [8,3,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1],40),([8,1,1,1,1,1],20),([8,3,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7968x7850,node8064x7850,node7296x7850,by simp⟩

theorem node130176x125610 : directEndpoint [8,3,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1,1,1],-80),([8,1,1,1,1,1,1,1],-40),([8,3,1,1,1,1],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32544x31402,node32640x31402,node31872x31402,by simp⟩

theorem node21632x31402 : directEndpoint [8,3,2,2] [2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node119936x125610 : directEndpoint [8,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1],-90),([8,3,1,1,1,1],90),([8,3,2,2],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29984x31402,node31872x31402,node21632x31402,by simp⟩

theorem node513152x502442 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],210),([8,3,1,1,1,1,1,1],-210),([8,3,2,2,1,1],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x125610,node130176x125610,node119936x125610,by simp⟩

theorem node29824x31402 : directEndpoint [8,3,2,1,1] [2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x125610 : directEndpoint [8,3,2,2,2] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2],48),([8,3,2,1,1],-20),([8,3,2,2],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21792x31402,node29824x31402,node21632x31402,by simp⟩

theorem node349312x502442 : directEndpoint [8,3,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],168),([8,3,2,2,1,1],-252),([8,3,2,2,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x125610,node119936x125610,node87168x125610,by simp⟩

theorem node1922176x2009770 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],-448),([8,3,2,2,1,1,1,1],672),([8,3,2,2,2,2],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x502442,node513152x502442,node349312x502442,by simp⟩

theorem node6784x7850 : directEndpoint [8,2,2,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31360x31402 : directEndpoint [8,2,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1],-40),([8,1,1,1,1,1],20),([8,2,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7840x7850,node8064x7850,node6784x7850,by simp⟩

theorem node129664x125610 : directEndpoint [8,2,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1,1,1],90),([8,1,1,1,1,1,1,1],-40),([8,2,2,1,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32416x31402,node32640x31402,node31360x31402,by simp⟩

theorem node25728x31402 : directEndpoint [8,3,3,1] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],-40),([8,2,2,1],20),([8,3,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6432x7850,node6784x7850,node7296x7850,by simp⟩

theorem node124032x125610 : directEndpoint [8,3,3,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1],160),([8,2,2,1,1,1],-80),([8,3,1,1,1,1],90),([8,3,3,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31008x31402,node31360x31402,node31872x31402,node25728x31402,by simp⟩

theorem node517248x502442 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],-420),([8,2,2,1,1,1,1,1],210),([8,3,1,1,1,1,1,1],-210),([8,3,3,1,1,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x125610,node129664x125610,node130176x125610,node124032x125610,by simp⟩

theorem node74880x125610 : directEndpoint [8,3,3,3] [2,2,2,2,2,2,2,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],-90),([8,3,2,2],72),([8,3,3,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18720x31402,node21632x31402,node25728x31402,by simp⟩

theorem node468096x502442 : directEndpoint [8,3,3,3,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (1344 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],420),([8,3,2,2,1,1],-252),([8,3,3,1,1,1],420),([8,3,3,3],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x125610,node119936x125610,node124032x125610,node74880x125610,by simp⟩

theorem node2040960x2009770 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-4536 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],-1260),([8,3,2,2,1,1,1,1],672),([8,3,3,1,1,1,1,1],-1260),([8,3,3,3,1,1],1344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x502442,node513152x502442,node517248x502442,node468096x502442,by simp⟩

theorem node337024x502442 : directEndpoint [8,3,3,3,2] [2,2,2,2,2,2,2,2,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2],-168),([8,3,2,2,2],140),([8,3,3,3],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84256x125610,node87168x125610,node74880x125610,by simp⟩

theorem node1385600x2009770 : directEndpoint [8,3,3,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (-3360 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],-896),([8,3,2,2,2,2],560),([8,3,3,3,1,1],1344),([8,3,3,3,2],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x502442,node349312x502442,node468096x502442,node337024x502442,by simp⟩

theorem node7677056x8039082 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (12600 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],3024),([8,3,2,2,2,2,1,1],-1680),([8,3,3,3,1,1,1,1],-4536),([8,3,3,3,2,2],-3360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2009770,node1922176x2009770,node2040960x2009770,node1385600x2009770,by simp⟩

theorem node26752x31402 : directEndpoint [8,4,2,1] [2,2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node125056x125610 : directEndpoint [8,4,2,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1],-90),([8,2,2,1,1,1],-80),([8,4,2,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31264x31402,node31360x31402,node26752x31402,by simp⟩

theorem node518272x502442 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],252),([8,2,2,1,1,1,1,1],210),([8,4,2,1,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x125610,node129664x125610,node125056x125610,by simp⟩

theorem node100480x125610 : directEndpoint [8,4,4,1] [2,2,2,2,2,2,2,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([6,4,4,1],80),([8,3,3,1],-90),([8,4,2,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25120x31402,node25728x31402,node26752x31402,by simp⟩

theorem node493696x502442 : directEndpoint [8,4,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],-420),([8,3,3,1,1,1],420),([8,4,2,1,1,1],-210),([8,4,4,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x125610,node124032x125610,node125056x125610,node100480x125610,by simp⟩

theorem node2066560x2009770 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (4536 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],1344),([8,3,3,1,1,1,1,1],-1260),([8,4,2,1,1,1,1,1],672),([8,4,4,1,1,1],-1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x502442,node517248x502442,node518272x502442,node493696x502442,by simp⟩

theorem node297088x502442 : directEndpoint [8,4,4,3] [2,2,2,2,2,2,2,2,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([6,4,4,3],210),([8,3,3,3],-252),([8,4,4,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74272x125610,node74880x125610,node100480x125610,by simp⟩

theorem node1869952x2009770 : directEndpoint [8,4,4,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-4536 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1],-1260),([8,3,3,3,1,1],1344),([8,4,4,1,1,1],-1260),([8,4,4,3],672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467488x502442,node468096x502442,node493696x502442,node297088x502442,by simp⟩

theorem node8161408x8039082 : directEndpoint [8,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (18144 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1,1,1],4536),([8,3,3,3,1,1,1,1],-4536),([8,4,4,1,1,1,1,1],4536),([8,4,4,3,1,1],-4536)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040352x2009770,node2040960x2009770,node2066560x2009770,node1869952x2009770,by simp⟩

theorem node1345664x2009770 : directEndpoint [8,4,4,3,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],448),([8,3,3,3,2],-560),([8,4,4,3],672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x502442,node337024x502442,node297088x502442,by simp⟩

theorem node5539968x8039082 : directEndpoint [8,4,4,3,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (12600 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2],3024),([8,3,3,3,2,2],-3360),([8,4,4,3,1,1],-4536),([8,4,4,3,2],1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384992x2009770,node1385600x2009770,node1869952x2009770,node1345664x2009770,by simp⟩

theorem node30705792x32156330 : directEndpoint [8,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (-55440 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2,1,1],-12096),([8,3,3,3,2,2,1,1],12600),([8,4,4,3,1,1,1,1],18144),([8,4,4,3,2,2],12600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676448x8039082,node7677056x8039082,node8161408x8039082,node5539968x8039082,by simp⟩

theorem node106624x125610 : directEndpoint [8,6,2,1] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([6,6,2,1],30),([8,4,2,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26656x31402,node26752x31402,by simp⟩

theorem node499840x502442 : directEndpoint [8,6,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1],-168),([8,4,2,1,1,1],-210),([8,6,2,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124960x125610,node125056x125610,node106624x125610,by simp⟩

theorem node2072704x2009770 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],560),([8,4,2,1,1,1,1,1],672),([8,6,2,1,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x502442,node518272x502442,node499840x502442,by simp⟩

theorem node401536x502442 : directEndpoint [8,6,4,1] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([6,6,4,1],140),([8,4,4,1],210),([8,6,2,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100384x125610,node100480x125610,node106624x125610,by simp⟩

theorem node1974400x2009770 : directEndpoint [8,6,4,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-3024 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],-896),([8,4,4,1,1,1],-1260),([8,6,2,1,1,1],-448),([8,6,4,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x502442,node493696x502442,node499840x502442,node401536x502442,by simp⟩

theorem node8265856x8039082 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (12600 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],3360),([8,4,4,1,1,1,1,1],4536),([8,6,2,1,1,1,1,1],1680),([8,6,4,1,1,1],-3024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2009770,node2066560x2009770,node2072704x2009770,node1974400x2009770,by simp⟩

theorem node1187968x2009770 : directEndpoint [8,6,4,3] [2,2,2,2,2,2,2,2,2,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],420),([8,4,4,3],672),([8,6,4,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x502442,node297088x502442,node401536x502442,by simp⟩

theorem node7479424x8039082 : directEndpoint [8,6,4,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-12096 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1],-3024),([8,4,4,3,1,1],-4536),([8,6,4,1,1,1],-3024),([8,6,4,3],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1869856x2009770,node1869952x2009770,node1974400x2009770,node1187968x2009770,by simp⟩

theorem node32645248x32156330 : directEndpoint [8,6,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (55440 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1,1,1],12600),([8,4,4,3,1,1,1,1],18144),([8,6,4,1,1,1,1,1],12600),([8,6,4,3,1,1],-12096)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8161312x8039082,node8161408x8039082,node8265856x8039082,node7479424x8039082,by simp⟩

theorem node5382272x8039082 : directEndpoint [8,6,4,3,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (4200 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],1008),([8,4,4,3,2],1680),([8,6,4,3],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2009770,node1345664x2009770,node1187968x2009770,by simp⟩

theorem node22159488x32156330 : directEndpoint [8,6,4,3,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (36960 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2],8064),([8,4,4,3,2,2],12600),([8,6,4,3,1,1],-12096),([8,6,4,3,2],4200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5539872x8039082,node5539968x8039082,node7479424x8039082,node5382272x8039082,by simp⟩

theorem node122822784x128625322 : directEndpoint [8,6,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (-184800 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2,1,1],-36960),([8,4,4,3,2,2,1,1],-55440),([8,6,4,3,1,1,1,1],55440),([8,6,4,3,2,2],36960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30705696x32156330,node30705792x32156330,node32645248x32156330,node22159488x32156330,by simp⟩

theorem pass128625322 : sourceCheck [2,2,2,2,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128625322]
  decide +kernel

#print axioms pass128625322
end
end KiwiLean.S0047.FiniteAtlas27
