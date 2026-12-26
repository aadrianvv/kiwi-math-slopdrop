import KiwiLean.S0047.FiniteAtlas27Source9
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node32640x30024 : directEndpoint [8,1,1,1,1,1,1,1] [4,3,2,2,2,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x30024 : directEndpoint [8,3,2,1,1] [4,3,2,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1921568 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,3,2,2,2,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],4),([8,3,2,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x30024,node29824x30024,by simp⟩

theorem node32400x30024 : directEndpoint [5,3,2,1,1,1,1,1] [4,3,2,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1921568 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,3,2,2,2,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],2),([8,1,1,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x30024,node32640x30024,by simp⟩

theorem node122822784x122980384 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,3,2,2,2,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],6),([8,6,2,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1921568,node2072704x1921568,by simp⟩

theorem pass122980384 : sourceCheck [6,6,4,3,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122980384]
  decide +kernel

theorem node32640x31304 : directEndpoint [8,1,1,1,1,1,1,1] [4,3,3,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x31304 : directEndpoint [8,3,2,1,1] [4,3,3,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2003488 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,3,3,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x31304,node29824x31304,by simp⟩

theorem node32400x31304 : directEndpoint [5,3,2,1,1,1,1,1] [4,3,3,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2003488 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,3,3,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],2),([8,1,1,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31304,node32640x31304,by simp⟩

theorem node122822784x128223264 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,3,3,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2003488,node2072704x2003488,by simp⟩

theorem pass128223264 : sourceCheck [6,6,4,3,3,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128223264]
  decide +kernel

theorem node32640x21064 : directEndpoint [8,1,1,1,1,1,1,1] [4,3,3,3,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x21064 : directEndpoint [8,3,2,1,1] [4,3,3,3,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1348128 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,3,3,3,2] = (-1 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-6),([8,3,2,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x21064,node29824x21064,by simp⟩

theorem node32400x21064 : directEndpoint [5,3,2,1,1,1,1,1] [4,3,3,3,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1348128 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,3,3,3,2] = (1 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],5),([8,1,1,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21064,node32640x21064,by simp⟩

theorem node122822784x86280224 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,3,3,3,2] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1348128,node2072704x1348128,by simp⟩

theorem pass86280224 : sourceCheck [6,6,4,3,3,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86280224]
  decide +kernel

theorem node1922176x2089504 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,4,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32648 : directEndpoint [5,3,2,1,1,1,1,1] [4,4,1,1,1,1,1,1,1] = (28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x32648 : directEndpoint [8,1,1,1,1,1,1,1] [4,4,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2089504 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,4,1,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],28),([8,1,1,1,1,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32648,node32640x32648,by simp⟩

theorem node122822784x133728288 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,4,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-12),([8,6,2,1,1,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2089504,node2072704x2089504,by simp⟩

theorem pass133728288 : sourceCheck [6,6,4,4,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133728288]
  decide +kernel

theorem node1922176x2007584 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,4,2,2,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x31368 : directEndpoint [5,3,2,1,1,1,1,1] [4,4,2,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x31368 : directEndpoint [8,1,1,1,1,1,1,1] [4,4,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2007584 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,4,2,2,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],4),([8,1,1,1,1,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31368,node32640x31368,by simp⟩

theorem node122822784x128485408 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,4,2,2,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],12),([8,6,2,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2007584,node2072704x2007584,by simp⟩

theorem pass128485408 : sourceCheck [6,6,4,4,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128485408]
  decide +kernel

theorem node1922176x2040352 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,4,3,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x31880 : directEndpoint [5,3,2,1,1,1,1,1] [4,4,3,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x31880 : directEndpoint [8,1,1,1,1,1,1,1] [4,4,3,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2040352 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,4,3,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-2),([8,1,1,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31880,node32640x31880,by simp⟩

theorem node122822784x130582560 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,4,3,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2040352,node2072704x2040352,by simp⟩

theorem pass130582560 : sourceCheck [6,6,4,4,3,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130582560]
  decide +kernel

theorem node1922176x1384992 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,4,3,2,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x21640 : directEndpoint [5,3,2,1,1,1,1,1] [4,4,3,2,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x21640 : directEndpoint [8,1,1,1,1,1,1,1] [4,4,3,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1384992 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,4,3,2,2] = (6 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-2),([8,1,1,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21640,node32640x21640,by simp⟩

theorem node122822784x88639520 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,4,3,2,2] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1384992,node2072704x1384992,by simp⟩

theorem pass88639520 : sourceCheck [6,6,4,4,3,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88639520]
  decide +kernel

theorem node1922176x2096160 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,1,1,1,1,1,1,1,1,1,1] = (522 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096160 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,1,1,1,1,1,1,1,1,1,1] = (-522 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134154272 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,1,1,1,1,1,1,1,1,1,1] = (1044 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],522),([8,6,2,1,1,1,1,1],-522)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096160,node2072704x2096160,by simp⟩

theorem pass134154272 : sourceCheck [6,6,5,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134154272]
  decide +kernel

theorem node1922176x2085920 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,2,2,1,1,1,1,1,1] = (26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2085920 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,2,2,1,1,1,1,1,1] = (-26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133498912 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,2,2,1,1,1,1,1,1] = (52 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],26),([8,6,2,1,1,1,1,1],-26)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2085920,node2072704x2085920,by simp⟩

theorem pass133498912 : sourceCheck [6,6,5,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133498912]
  decide +kernel

theorem node1922176x1922080 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,2,2,2,2,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1922080 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,2,2,2,2,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x123013152 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,2,2,2,2,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1922080,node2072704x1922080,by simp⟩

theorem pass123013152 : sourceCheck [6,6,5,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123013152]
  decide +kernel

theorem node1922176x2090016 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,3,1,1,1,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2090016 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,3,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133761056 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,3,1,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],15),([8,6,2,1,1,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2090016,node2072704x2090016,by simp⟩

theorem pass133761056 : sourceCheck [6,6,5,3,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133761056]
  decide +kernel

theorem node1922176x2008096 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,3,2,2,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2008096 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,3,2,2,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128518176 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,3,2,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2008096,node2072704x2008096,by simp⟩

theorem pass128518176 : sourceCheck [6,6,5,3,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128518176]
  decide +kernel

theorem node1922176x2040864 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,3,3,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2040864 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,3,3,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x130615328 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,3,3,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],3),([8,6,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2040864,node2072704x2040864,by simp⟩

theorem pass130615328 : sourceCheck [6,6,5,3,3,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130615328]
  decide +kernel

theorem node1922176x1385504 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,3,3,2,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1385504 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,3,3,2,2] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x88672288 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,3,3,2,2] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1385504,node2072704x1385504,by simp⟩

theorem pass88672288 : sourceCheck [6,6,5,3,3,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88672288]
  decide +kernel

theorem node1922176x2049056 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,4,2,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2049056 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,4,2,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131139616 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,4,2,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2049056,node2072704x2049056,by simp⟩

theorem pass131139616 : sourceCheck [6,6,5,4,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131139616]
  decide +kernel

theorem node1922176x1393696 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,4,2,2,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1393696 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,4,2,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x89196576 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,4,2,2,2] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1393696,node2072704x1393696,by simp⟩

theorem pass89196576 : sourceCheck [6,6,5,4,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89196576]
  decide +kernel

theorem node1922176x1721376 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,4,3,2,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1721376 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,4,3,2,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x110168096 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,4,3,2,1] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1721376,node2072704x1721376,by simp⟩

theorem pass110168096 : sourceCheck [6,6,5,4,3,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x110168096]
  decide +kernel

theorem node1922176x1852448 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,4,4,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1852448 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,4,4,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x118556704 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,4,4,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-2),([8,6,2,1,1,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1852448,node2072704x1852448,by simp⟩

theorem pass118556704 : sourceCheck [6,6,5,4,4,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x118556704]
  decide +kernel

theorem node1922176x2065440 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,5,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2065440 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,5,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132188192 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,5,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],12),([8,6,2,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2065440,node2072704x2065440,by simp⟩

theorem pass132188192 : sourceCheck [6,6,5,5,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132188192]
  decide +kernel

theorem node1922176x1737760 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,5,2,2,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1737760 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,5,2,2,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111216672 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,5,2,2,1] = (-8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-4),([8,6,2,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1737760,node2072704x1737760,by simp⟩

theorem pass111216672 : sourceCheck [6,6,5,5,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111216672]
  decide +kernel

theorem node1922176x1082400 : directEndpoint [8,3,2,2,2,2,1,1] [6,5,5,5] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1082400 : directEndpoint [8,6,2,1,1,1,1,1] [6,5,5,5] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x69273632 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,5,5,5] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1082400,node2072704x1082400,by simp⟩

theorem pass69273632 : sourceCheck [6,6,5,5,5] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x69273632]
  decide +kernel

theorem node1922176x2091040 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2091040 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,2,1,1,1,1,1,1,1] = (18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133826592 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-18),([8,6,2,1,1,1,1,1],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2091040,node2072704x2091040,by simp⟩

theorem pass133826592 : sourceCheck [6,6,6,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133826592]
  decide +kernel

theorem node1922176x2009120 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,2,2,2,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2009120 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128583712 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,2,2,2,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2009120,node2072704x2009120,by simp⟩

theorem pass128583712 : sourceCheck [6,6,6,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128583712]
  decide +kernel

theorem node1922176x2050080 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,3,2,1,1,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2050080 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,3,2,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131205152 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,3,2,1,1,1,1] = (-18 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-9),([8,6,2,1,1,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2050080,node2072704x2050080,by simp⟩

theorem pass131205152 : sourceCheck [6,6,6,3,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131205152]
  decide +kernel

theorem node1922176x1394720 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,3,2,2,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1394720 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,3,2,2,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x89262112 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,3,2,2,2] = (6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],3),([8,6,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1394720,node2072704x1394720,by simp⟩

theorem pass89262112 : sourceCheck [6,6,6,3,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89262112]
  decide +kernel

theorem node1922176x2066464 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,4,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2066464 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,4,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132253728 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,4,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-12),([8,6,2,1,1,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2066464,node2072704x2066464,by simp⟩

theorem pass132253728 : sourceCheck [6,6,6,4,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132253728]
  decide +kernel

theorem node1922176x1869856 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,4,3,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1869856 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,4,3,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x119670816 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,4,3,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-3),([8,6,2,1,1,1,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1869856,node2072704x1869856,by simp⟩

theorem pass119670816 : sourceCheck [6,6,6,4,3,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x119670816]
  decide +kernel

theorem node1922176x1902624 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,5,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1902624 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,5,2,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x121767968 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,5,2,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-3),([8,6,2,1,1,1,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1902624,node2072704x1902624,by simp⟩

theorem pass121767968 : sourceCheck [6,6,6,5,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x121767968]
  decide +kernel

theorem node1922176x1116192 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,5,4] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1116192 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,5,4] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x71436320 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,5,4] = (6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],3),([8,6,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1116192,node2072704x1116192,by simp⟩

theorem pass71436320 : sourceCheck [6,6,6,5,4] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x71436320]
  decide +kernel

theorem node1922176x1968160 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,6,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1968160 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,6,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x125962272 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,6,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1968160,node2072704x1968160,by simp⟩

theorem pass125962272 : sourceCheck [6,6,6,6,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x125962272]
  decide +kernel

theorem node1922176x1181728 : directEndpoint [8,3,2,2,2,2,1,1] [6,6,6,3] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1181728 : directEndpoint [8,6,2,1,1,1,1,1] [6,6,6,3] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x75630624 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,6,6,3] = (6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],3),([8,6,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1181728,node2072704x1181728,by simp⟩

theorem pass75630624 : sourceCheck [6,6,6,6,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x75630624]
  decide +kernel

theorem node255120x262142 : directEndpoint [5,3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-500500 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node173200x262142 : directEndpoint [5,3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-320320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1048570 : directEndpoint [5,3,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1241240 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-180180),([5,3,2,2,2,2,1,1],-600600),([5,3,3,3,1,1,1,1],-500500),([5,3,3,3,2,2],-320320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262142,node240272x262142,node255120x262142,node173200x262142,by simp⟩

theorem node231456x262142 : directEndpoint [6,6,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (320320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node231552x262142 : directEndpoint [8,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (500500 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x262142 : directEndpoint [8,6,4] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (180180 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1048570 : directEndpoint [8,6,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1241240 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1],320320),([8,4,4,1,1],500500),([8,6,2,1,1],600600),([8,6,4],180180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node231456x262142,node231552x262142,node237696x262142,node139392x262142,by simp⟩

theorem node122822784x134217024 : directEndpoint [8,6,4,3,2,2,1,1] [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2482480 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1241240),([8,6,4,1,1],1241240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048570,node925824x1048570,by simp⟩

theorem pass134217024 : sourceCheck [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134217024]
  decide +kernel

theorem node30036x32766 : directEndpoint [3,2,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-3861 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x32766 : directEndpoint [5,2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-10725 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21840x32766 : directEndpoint [5,2,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4004 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x131066 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (10868 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-3861),([5,2,2,2,1,1,1,1],-10725),([5,2,2,2,2,2],-4004)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32766,node32080x32766,node21840x32766,by simp⟩

theorem node959632x1048532 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (10868 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],10868)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131066,by simp⟩

theorem node925824x1048532 : directEndpoint [8,6,4,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (10868 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134212160 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (21736 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],10868),([8,6,4,1,1],10868)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048532,node925824x1048532,by simp⟩

theorem pass134212160 : sourceCheck [7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134212160]
  decide +kernel

theorem node7504x8186 : directEndpoint [5,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x32746 : directEndpoint [5,2,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (435 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],294),([5,2,1,1,1,1,1,1],-21),([5,2,2,2,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8186,node8144x8186,node7504x8186,by simp⟩

theorem node21840x32746 : directEndpoint [5,2,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2],111),([5,2,2,2,1,1],-120),([5,2,2,2,2],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5460x8186,node7504x8186,node5456x8186,by simp⟩

theorem node120144x130986 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1036 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-405),([5,2,2,2,1,1,1,1],435),([5,2,2,2,2,2],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32746,node32080x32746,node21840x32746,by simp⟩

theorem node959632x1047892 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1036 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-1036)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130986,by simp⟩

theorem node7712x8186 : directEndpoint [6,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6176x8186 : directEndpoint [6,6,1] [2,2,1,1,1,1,1,1,1,1,1] = (111 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30752x32746 : directEndpoint [6,6,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-196 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-35),([6,4,1,1,1],-120),([6,6,1],111)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8186,node7712x8186,node6176x8186,by simp⟩

theorem node6272x8186 : directEndpoint [8,4,1] [2,2,1,1,1,1,1,1,1,1,1] = (294 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30848x32746 : directEndpoint [8,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-435 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1],-120),([8,2,1,1,1],-21),([8,4,1],294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7712x8186,node7808x8186,node6272x8186,by simp⟩

theorem node24704x32746 : directEndpoint [8,6,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (405 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x130986 : directEndpoint [8,6,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1036 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1],-196),([8,4,1,1,1],-435),([8,6,1],405)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30752x32746,node30848x32746,node24704x32746,by simp⟩

theorem node925824x1047892 : directEndpoint [8,6,4,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1036 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1],-1036)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123008x130986,by simp⟩

theorem node122822784x134130240 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2072 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-1036),([8,6,4,1,1],-1036)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047892,node925824x1047892,by simp⟩

theorem pass134130240 : sourceCheck [7,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134130240]
  decide +kernel

theorem node7504x8106 : directEndpoint [5,2,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x32426 : directEndpoint [5,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],14),([5,2,1,1,1,1,1,1],-21),([5,2,2,2,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8106,node8144x8106,node7504x8106,by simp⟩

theorem node21840x32426 : directEndpoint [5,2,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2],7),([5,2,2,2,1,1],-40),([5,2,2,2,2],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5460x8106,node7504x8106,node5456x8106,by simp⟩

theorem node120144x129706 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-21),([5,2,2,2,1,1,1,1],75),([5,2,2,2,2,2],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32426,node32080x32426,node21840x32426,by simp⟩

theorem node959632x1037652 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x129706,by simp⟩

theorem node7712x8106 : directEndpoint [6,4,1,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6176x8106 : directEndpoint [6,6,1] [2,2,2,2,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30752x32426 : directEndpoint [6,6,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-3),([6,4,1,1,1],-40),([6,6,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8106,node7712x8106,node6176x8106,by simp⟩

theorem node6272x8106 : directEndpoint [8,4,1] [2,2,2,2,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30848x32426 : directEndpoint [8,4,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-75 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1],-40),([8,2,1,1,1],-21),([8,4,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7712x8106,node7808x8106,node6272x8106,by simp⟩

theorem node24704x32426 : directEndpoint [8,6,1] [2,2,2,2,2,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x129706 : directEndpoint [8,6,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1],-44),([8,4,1,1,1],-75),([8,6,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30752x32426,node30848x32426,node24704x32426,by simp⟩

theorem node925824x1037652 : directEndpoint [8,6,4,1,1] [3,2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123008x129706,by simp⟩

theorem node122822784x132819520 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,2,2,2,2,2,2,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-140),([8,6,4,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037652,node925824x1037652,by simp⟩

theorem pass132819520 : sourceCheck [7,3,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819520]
  decide +kernel

theorem node7504x6826 : directEndpoint [5,2,2,2,1,1] [2,2,2,2,2,2,1] = (-24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x27306 : directEndpoint [5,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,1] = (35 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],6),([5,2,1,1,1,1,1,1],-5),([5,2,2,2,1,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x6826,node8144x6826,node7504x6826,by simp⟩

theorem node21840x27306 : directEndpoint [5,2,2,2,2,2] [2,2,2,2,2,2,2,1] = (84 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2],15),([5,2,2,2,1,1],-24),([5,2,2,2,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5460x6826,node7504x6826,node5456x6826,by simp⟩

theorem node120144x109226 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-21),([5,2,2,2,1,1,1,1],35),([5,2,2,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x27306,node32080x27306,node21840x27306,by simp⟩

theorem node959632x873812 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x109226,by simp⟩

theorem node7712x6826 : directEndpoint [6,4,1,1,1] [2,2,2,2,2,2,1] = (-24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6176x6826 : directEndpoint [6,6,1] [2,2,2,2,2,2,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30752x27306 : directEndpoint [6,6,1,1,1] [2,2,2,2,2,2,2,1] = (-84 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],45),([6,4,1,1,1],-24),([6,6,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x6826,node7712x6826,node6176x6826,by simp⟩

theorem node7808x6826 : directEndpoint [8,2,1,1,1] [2,2,2,2,2,2,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6272x6826 : directEndpoint [8,4,1] [2,2,2,2,2,2,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30848x27306 : directEndpoint [8,4,1,1,1] [2,2,2,2,2,2,2,1] = (-35 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1],-24),([8,2,1,1,1],-5),([8,4,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7712x6826,node7808x6826,node6272x6826,by simp⟩

theorem node24704x27306 : directEndpoint [8,6,1] [2,2,2,2,2,2,2,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x109226 : directEndpoint [8,6,1,1,1] [2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1],-84),([8,4,1,1,1],-35),([8,6,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30752x27306,node30848x27306,node24704x27306,by simp⟩

theorem node925824x873812 : directEndpoint [8,6,4,1,1] [3,2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123008x109226,by simp⟩

theorem node122822784x111848000 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,2,2,2,2,2,2,2,2,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-140),([8,6,4,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x873812,node925824x873812,by simp⟩

theorem pass111848000 : sourceCheck [7,3,2,2,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111848000]
  decide +kernel

theorem node120144x131028 : directEndpoint [5,2,2,2,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (248 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],173),([5,2,2,1,1,1,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16378,node16208x16378,by simp⟩

theorem node959632x1048228 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (248 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],248)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131028,by simp⟩

theorem node925824x1048228 : directEndpoint [8,6,4,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (248 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134173248 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (496 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],248),([8,6,4,1,1],248)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048228,node925824x1048228,by simp⟩

theorem pass134173248 : sourceCheck [7,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173248]
  decide +kernel

theorem node120144x130388 : directEndpoint [5,2,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],33),([5,2,2,1,1,1,1,1],-97)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16298,node16208x16298,by simp⟩

theorem node959632x1043108 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130388,by simp⟩

theorem node925824x1043108 : directEndpoint [8,6,4,1,1] [3,3,2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133517888 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,2,2,2,2,1,1,1,1,1,1] = (-128 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-64),([8,6,4,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1043108,node925824x1043108,by simp⟩

theorem pass133517888 : sourceCheck [7,3,3,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133517888]
  decide +kernel

theorem node120144x120148 : directEndpoint [5,2,2,2,2,2,1,1] [3,2,2,2,2,2,2,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([5,2,2,1,1,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15018,node16208x15018,by simp⟩

theorem node959632x961188 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,2,2,2,2,2,2,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x120148,by simp⟩

theorem node925824x961188 : directEndpoint [8,6,4,1,1] [3,3,2,2,2,2,2,2,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x123032128 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,2,2,2,2,2,2,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],40),([8,6,4,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x961188,node925824x961188,by simp⟩

theorem pass123032128 : sourceCheck [7,3,3,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032128]
  decide +kernel

theorem node120144x131044 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (1760 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1048356 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1,1] = (1760 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],1760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131044,by simp⟩

theorem node925824x1048356 : directEndpoint [8,6,4,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1,1] = (1760 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134189632 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,1,1,1,1,1,1,1,1,1,1,1] = (3520 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1760),([8,6,4,1,1],1760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048356,node925824x1048356,by simp⟩

theorem pass134189632 : sourceCheck [7,3,3,3,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134189632]
  decide +kernel

theorem node120144x130724 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,2,2,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],26),([5,2,2,1,1,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16340,node16208x16340,by simp⟩

theorem node959632x1045796 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,2,2,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130724,by simp⟩

theorem node925824x1045796 : directEndpoint [8,6,4,1,1] [3,3,3,2,2,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133861952 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,2,2,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-4),([8,6,4,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1045796,node925824x1045796,by simp⟩

theorem pass133861952 : sourceCheck [7,3,3,3,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133861952]
  decide +kernel

theorem node120144x125604 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,2,2,2,2,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],6),([5,2,2,1,1,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15700,node16208x15700,by simp⟩

theorem node959632x1004836 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,2,2,2,2,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x125604,by simp⟩

theorem node925824x1004836 : directEndpoint [8,6,4,1,1] [3,3,3,2,2,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128619072 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,2,2,2,2,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],8),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1004836,node925824x1004836,by simp⟩

theorem pass128619072 : sourceCheck [7,3,3,3,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128619072]
  decide +kernel

theorem node120144x130852 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,1,1,1,1,1,1,1,1] = (86 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],29),([5,2,2,1,1,1,1,1],57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16356,node16208x16356,by simp⟩

theorem node959632x1046820 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,1,1,1,1,1,1,1,1] = (86 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],86)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130852,by simp⟩

theorem node925824x1046820 : directEndpoint [8,6,4,1,1] [3,3,3,3,1,1,1,1,1,1,1,1] = (86 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133993024 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,3,1,1,1,1,1,1,1,1] = (172 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],86),([8,6,4,1,1],86)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1046820,node925824x1046820,by simp⟩

theorem pass133993024 : sourceCheck [7,3,3,3,3,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133993024]
  decide +kernel

theorem node120144x128292 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,2,2,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([5,2,2,1,1,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16036,node16208x16036,by simp⟩

theorem node959632x1026340 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,2,2,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x128292,by simp⟩

theorem node925824x1026340 : directEndpoint [8,6,4,1,1] [3,3,3,3,2,2,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131371584 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,3,2,2,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],14),([8,6,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026340,node925824x1026340,by simp⟩

theorem pass131371584 : sourceCheck [7,3,3,3,3,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131371584]
  decide +kernel

theorem node120144x87332 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,2,2,2,2] = (-10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([5,2,2,1,1,1,1,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10916,node16208x10916,by simp⟩

theorem node959632x698660 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,2,2,2,2] = (-10 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x87332,by simp⟩

theorem node925824x698660 : directEndpoint [8,6,4,1,1] [3,3,3,3,2,2,2,2] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x89428544 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,3,2,2,2,2] = (-20 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-10),([8,6,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x698660,node925824x698660,by simp⟩

theorem pass89428544 : sourceCheck [7,3,3,3,3,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89428544]
  decide +kernel

theorem node120144x129316 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,3,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([5,2,2,1,1,1,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16164,node16208x16164,by simp⟩

theorem node959632x1034532 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,3,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x129316,by simp⟩

theorem node925824x1034532 : directEndpoint [8,6,4,1,1] [3,3,3,3,3,1,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132420160 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,3,3,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],5),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1034532,node925824x1034532,by simp⟩

theorem pass132420160 : sourceCheck [7,3,3,3,3,3,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132420160]
  decide +kernel

theorem node16208x13604 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,3,2,2,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x108836 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,3,2,2,1] = (5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([5,2,2,1,1,1,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x13604,node16208x13604,by simp⟩

theorem node959632x870692 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,3,2,2,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x108836,by simp⟩

theorem node925824x870692 : directEndpoint [8,6,4,1,1] [3,3,3,3,3,2,2,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111448640 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,3,3,2,2,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],5),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x870692,node925824x870692,by simp⟩

theorem pass111448640 : sourceCheck [7,3,3,3,3,3,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111448640]
  decide +kernel

theorem node120144x117028 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,3,3,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([5,2,2,1,1,1,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14628,node16208x14628,by simp⟩

theorem node959632x936228 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,3,3,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x117028,by simp⟩

theorem node925824x936228 : directEndpoint [8,6,4,1,1] [3,3,3,3,3,3,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x119837248 : directEndpoint [8,6,4,3,2,2,1,1] [7,3,3,3,3,3,3,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],5),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x936228,node925824x936228,by simp⟩

theorem pass119837248 : sourceCheck [7,3,3,3,3,3,3,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x119837248]
  decide +kernel

theorem node959632x1048552 : directEndpoint [5,3,3,3,2,2,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-56056 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-42042),([5,3,3,3,2],-14014)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65534,node42128x65534,by simp⟩

theorem node925824x1048552 : directEndpoint [8,6,4,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-56056 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134214720 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-112112 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-56056),([8,6,4,1,1],-56056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048552,node925824x1048552,by simp⟩

theorem pass134214720 : sourceCheck [7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134214720]
  decide +kernel

theorem node959632x1048232 : directEndpoint [5,3,3,3,2,2,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1064 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],686),([5,3,3,3,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65514,node42128x65514,by simp⟩

theorem node925824x1048232 : directEndpoint [8,6,4,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1064 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-378),([8,3,3,1,1],-686)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65514,node58496x65514,by simp⟩

theorem node122822784x134173760 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2128 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1064),([8,6,4,1,1],1064)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048232,node925824x1048232,by simp⟩

theorem pass134173760 : sourceCheck [7,4,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173760]
  decide +kernel

theorem node959632x1043112 : directEndpoint [5,3,3,3,2,2,1,1] [4,2,2,2,2,2,1,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],230),([5,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65194,node42128x65194,by simp⟩

theorem node925824x1043112 : directEndpoint [8,6,4,1,1] [4,2,2,2,2,2,1,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],30),([8,3,3,1,1],-230)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65194,node58496x65194,by simp⟩

theorem node122822784x133518400 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,2,2,2,2,2,1,1,1,1,1,1] = (400 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],200),([8,6,4,1,1],200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1043112,node925824x1043112,by simp⟩

theorem pass133518400 : sourceCheck [7,4,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133518400]
  decide +kernel

theorem node959632x961192 : directEndpoint [5,3,3,3,2,2,1,1] [4,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-210),([5,3,3,3,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x60074,node42128x60074,by simp⟩

theorem node925824x961192 : directEndpoint [8,6,4,1,1] [4,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],70),([8,3,3,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x60074,node58496x60074,by simp⟩

theorem node122822784x123032640 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,2,2,2,2,2,2,2,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-280),([8,6,4,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x961192,node925824x961192,by simp⟩

theorem pass123032640 : sourceCheck [7,4,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032640]
  decide +kernel

theorem node64656x65524 : directEndpoint [5,3,3,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (693 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x65524 : directEndpoint [5,3,3,3,2] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (-385 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1048392 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,2,1,1,1,1,1,1,1,1,1,1,1] = (308 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],693),([5,3,3,3,2],-385)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65524,node42128x65524,by simp⟩

theorem node57872x65524 : directEndpoint [5,5,4,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (385 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65524 : directEndpoint [8,3,3,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (-693 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1048392 : directEndpoint [8,6,4,1,1] [4,3,2,1,1,1,1,1,1,1,1,1,1,1] = (308 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],385),([8,3,3,1,1],-693)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65524,node58496x65524,by simp⟩

theorem node122822784x134194240 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,2,1,1,1,1,1,1,1,1,1,1,1] = (616 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],308),([8,6,4,1,1],308)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048392,node925824x1048392,by simp⟩

theorem pass134194240 : sourceCheck [7,4,3,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134194240]
  decide +kernel

theorem node7312x8170 : directEndpoint [5,3,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x65364 : directEndpoint [5,3,3,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],91),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8170,node7312x8170,by simp⟩

theorem node42128x65364 : directEndpoint [5,3,3,3,2] [3,2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8170,node7312x8170,by simp⟩

theorem node959632x1045832 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,2,2,2,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-91),([5,3,3,3,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65364,node42128x65364,by simp⟩

theorem node57872x65364 : directEndpoint [5,5,4,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,5,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7696x8170,by simp⟩

theorem node58496x65364 : directEndpoint [8,3,3,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (91 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([8,2,1,1,1],-91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7808x8170,by simp⟩

theorem node925824x1045832 : directEndpoint [8,6,4,1,1] [4,3,2,2,2,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-63),([8,3,3,1,1],91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65364,node58496x65364,by simp⟩

theorem node122822784x133866560 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,2,2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-28),([8,6,4,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1045832,node925824x1045832,by simp⟩

theorem pass133866560 : sourceCheck [7,4,3,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133866560]
  decide +kernel

theorem node7312x7850 : directEndpoint [5,3,3,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x62804 : directEndpoint [5,3,3,1,1,1,1,1] [3,2,2,2,2,2,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-5),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x7850,node7312x7850,by simp⟩

theorem node42128x62804 : directEndpoint [5,3,3,3,2] [3,2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x7850,node7312x7850,by simp⟩

theorem node959632x1004872 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([5,3,3,3,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x62804,node42128x62804,by simp⟩

theorem node57872x62804 : directEndpoint [5,5,4,1,1] [3,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7696x7850,by simp⟩

theorem node58496x62804 : directEndpoint [8,3,3,1,1] [3,2,2,2,2,2,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([8,2,1,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7808x7850,by simp⟩

theorem node925824x1004872 : directEndpoint [8,6,4,1,1] [4,3,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-15),([8,3,3,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x62804,node58496x62804,by simp⟩

theorem node122822784x128623680 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],20),([8,6,4,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1004872,node925824x1004872,by simp⟩

theorem pass128623680 : sourceCheck [7,4,3,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128623680]
  decide +kernel

theorem node64656x65444 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x65444 : directEndpoint [5,3,3,3,2] [3,3,2,1,1,1,1,1,1,1,1] = (-49 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1047112 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,3,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],21),([5,3,3,3,2],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65444,node42128x65444,by simp⟩

theorem node925824x1047112 : directEndpoint [8,6,4,1,1] [4,3,3,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134030400 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,3,2,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-28),([8,6,4,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047112,node925824x1047112,by simp⟩

theorem pass134030400 : sourceCheck [7,4,3,3,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134030400]
  decide +kernel

theorem node64656x64164 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,2,2,2,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x64164 : directEndpoint [5,3,3,3,2] [3,3,2,2,2,1,1,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1026632 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,3,2,2,2,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([5,3,3,3,2],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64164,node42128x64164,by simp⟩

theorem node925824x1026632 : directEndpoint [8,6,4,1,1] [4,3,3,2,2,2,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131408960 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,3,2,2,2,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-4),([8,6,4,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026632,node925824x1026632,by simp⟩

theorem pass131408960 : sourceCheck [7,4,3,3,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131408960]
  decide +kernel

theorem node64656x43684 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,2,2,2,2,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x43684 : directEndpoint [5,3,3,3,2] [3,3,2,2,2,2,2] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x698952 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,3,2,2,2,2,2] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([5,3,3,3,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43684,node42128x43684,by simp⟩

theorem node925824x698952 : directEndpoint [8,6,4,1,1] [4,3,3,2,2,2,2,2] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x89465920 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,3,2,2,2,2,2] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],20),([8,6,4,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x698952,node925824x698952,by simp⟩

theorem pass89465920 : sourceCheck [7,4,3,3,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89465920]
  decide +kernel

theorem node64656x64804 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,2,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x64804 : directEndpoint [5,3,3,3,2] [3,3,3,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1036872 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,3,3,2,1,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],6),([5,3,3,3,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64804,node42128x64804,by simp⟩

theorem node925824x1036872 : directEndpoint [8,6,4,1,1] [4,3,3,3,2,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132719680 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,3,3,2,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],14),([8,6,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1036872,node925824x1036872,by simp⟩

theorem pass132719680 : sourceCheck [7,4,3,3,3,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132719680]
  decide +kernel


def rows87 : List (List ℕ) := [[6,6,4,3,2,2,1,1,1,1],[6,6,4,3,2,2,2,1,1],[6,6,4,3,2,2,2,2],[6,6,4,3,3,1,1,1,1,1],[6,6,4,3,3,2,1,1,1],[6,6,4,3,3,2,2,1],[6,6,4,3,3,3,1,1],[6,6,4,3,3,3,2],[6,6,4,4,1,1,1,1,1,1,1],[6,6,4,4,2,1,1,1,1,1],[6,6,4,4,2,2,1,1,1],[6,6,4,4,2,2,2,1],[6,6,4,4,3,1,1,1,1],[6,6,4,4,3,2,1,1],[6,6,4,4,3,2,2],[6,6,4,4,3,3,1]]
theorem src87 : rows87.all sourceCheck = true := by
  simp only [rows87,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass122980384,by decide +kernel,by decide +kernel,pass128223264,by decide +kernel,by decide +kernel,pass86280224,pass133728288,by decide +kernel,pass128485408,by decide +kernel,pass130582560,by decide +kernel,pass88639520,by decide +kernel⟩
theorem norm87 : (rows87.map (sourceTerm 27 X)).sum = (117233253605602739404800000 : ℤ) := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 27 X true)).sum = (447358816681995777637478400000 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 27 X false)).sum = (206451062015076922627584000000 : ℤ) := by decide +kernel

def rows88 : List (List ℕ) := [[6,6,4,4,4,1,1,1],[6,6,4,4,4,2,1],[6,6,4,4,4,3],[6,6,5,1,1,1,1,1,1,1,1,1,1],[6,6,5,2,1,1,1,1,1,1,1,1],[6,6,5,2,2,1,1,1,1,1,1],[6,6,5,2,2,2,1,1,1,1],[6,6,5,2,2,2,2,1,1],[6,6,5,2,2,2,2,2],[6,6,5,3,1,1,1,1,1,1,1],[6,6,5,3,2,1,1,1,1,1],[6,6,5,3,2,2,1,1,1],[6,6,5,3,2,2,2,1],[6,6,5,3,3,1,1,1,1],[6,6,5,3,3,2,1,1],[6,6,5,3,3,2,2]]
theorem src88 : rows88.all sourceCheck = true := by
  simp only [rows88,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,pass134154272,by decide +kernel,pass133498912,by decide +kernel,pass123013152,by decide +kernel,pass133761056,by decide +kernel,pass128518176,by decide +kernel,pass130615328,by decide +kernel,pass88672288⟩
theorem norm88 : (rows88.map (sourceTerm 27 X)).sum = (34956727719795424198656000 : ℤ) := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 27 X true)).sum = (10324470720311062213678940160000 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 27 X false)).sum = (10618522738588435931211055104000 : ℤ) := by decide +kernel

def rows89 : List (List ℕ) := [[6,6,5,3,3,3,1],[6,6,5,4,1,1,1,1,1,1],[6,6,5,4,2,1,1,1,1],[6,6,5,4,2,2,1,1],[6,6,5,4,2,2,2],[6,6,5,4,3,1,1,1],[6,6,5,4,3,2,1],[6,6,5,4,3,3],[6,6,5,4,4,1,1],[6,6,5,4,4,2],[6,6,5,5,1,1,1,1,1],[6,6,5,5,2,1,1,1],[6,6,5,5,2,2,1],[6,6,5,5,3,1,1],[6,6,5,5,3,2],[6,6,5,5,4,1]]
theorem src89 : rows89.all sourceCheck = true := by
  simp only [rows89,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass131139616,by decide +kernel,pass89196576,by decide +kernel,pass110168096,by decide +kernel,pass118556704,by decide +kernel,pass132188192,by decide +kernel,pass111216672,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm89 : (rows89.map (sourceTerm 27 X)).sum = (76524554748773419352064000 : ℤ) := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 27 X true)).sum = (15284746376698353588633600000 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 27 X false)).sum = (15439610297770970152697856000 : ℤ) := by decide +kernel

def rows90 : List (List ℕ) := [[6,6,5,5,5],[6,6,6,1,1,1,1,1,1,1,1,1],[6,6,6,2,1,1,1,1,1,1,1],[6,6,6,2,2,1,1,1,1,1],[6,6,6,2,2,2,1,1,1],[6,6,6,2,2,2,2,1],[6,6,6,3,1,1,1,1,1,1],[6,6,6,3,2,1,1,1,1],[6,6,6,3,2,2,1,1],[6,6,6,3,2,2,2],[6,6,6,3,3,1,1,1],[6,6,6,3,3,2,1],[6,6,6,3,3,3],[6,6,6,4,1,1,1,1,1],[6,6,6,4,2,1,1,1],[6,6,6,4,2,2,1]]
theorem src90 : rows90.all sourceCheck = true := by
  simp only [rows90,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass69273632,by decide +kernel,pass133826592,by decide +kernel,pass128583712,by decide +kernel,by decide +kernel,pass131205152,by decide +kernel,pass89262112,by decide +kernel,by decide +kernel,by decide +kernel,pass132253728,by decide +kernel,by decide +kernel⟩
theorem norm90 : (rows90.map (sourceTerm 27 X)).sum = (39594579522751389007872000 : ℤ) := by decide +kernel
theorem pos90 : (rows90.map (finiteEnergyTerm 27 X true)).sum = (142401494760481009557504000000 : ℤ) := by decide +kernel
theorem neg90 : (rows90.map (finiteEnergyTerm 27 X false)).sum = (104195620577586149441077248000 : ℤ) := by decide +kernel

def rows91 : List (List ℕ) := [[6,6,6,4,3,1,1],[6,6,6,4,3,2],[6,6,6,4,4,1],[6,6,6,5,1,1,1,1],[6,6,6,5,2,1,1],[6,6,6,5,2,2],[6,6,6,5,3,1],[6,6,6,5,4],[6,6,6,6,1,1,1],[6,6,6,6,2,1],[6,6,6,6,3],[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src91 : rows91.all sourceCheck = true := by
  simp only [rows91,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass119670816,by decide +kernel,by decide +kernel,by decide +kernel,pass121767968,by decide +kernel,by decide +kernel,pass71436320,pass125962272,by decide +kernel,pass75630624,by decide +kernel,by decide +kernel,pass134217024,by decide +kernel,pass134206784⟩
theorem norm91 : (rows91.map (sourceTerm 27 X)).sum = (126198649271673446307840000 : ℤ) := by decide +kernel
theorem pos91 : (rows91.map (finiteEnergyTerm 27 X true)).sum = (179226676801929375612280661420705218560000 : ℤ) := by decide +kernel
theorem neg91 : (rows91.map (finiteEnergyTerm 27 X false)).sum = (179226640203791644517370624364660162560000 : ℤ) := by decide +kernel

def rows92 : List (List ℕ) := [[7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,2,1,1,1,1,1,1],[7,2,2,2,2,2,2,2,2,1,1,1,1],[7,2,2,2,2,2,2,2,2,2,1,1],[7,2,2,2,2,2,2,2,2,2,2],[7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,2,1,1,1,1,1,1,1],[7,3,2,2,2,2,2,2,1,1,1,1,1],[7,3,2,2,2,2,2,2,2,1,1,1],[7,3,2,2,2,2,2,2,2,2,1],[7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src92 : rows92.all sourceCheck = true := by
  simp only [rows92,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134042944,by decide +kernel,pass131421504,by decide +kernel,pass89478464,by decide +kernel,by decide +kernel,pass134212160,by decide +kernel,pass134130240,by decide +kernel,pass132819520,by decide +kernel,pass111848000,by decide +kernel⟩
theorem norm92 : (rows92.map (sourceTerm 27 X)).sum = (107826191637937093601280000 : ℤ) := by decide +kernel
theorem pos92 : (rows92.map (finiteEnergyTerm 27 X true)).sum = (593867944219787758012705912258560000 : ℤ) := by decide +kernel
theorem neg92 : (rows92.map (finiteEnergyTerm 27 X false)).sum = (555522410473395204539198425006080000 : ℤ) := by decide +kernel

def rows93 : List (List ℕ) := [[7,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,2,1,1,1,1,1,1,1,1],[7,3,3,2,2,2,2,1,1,1,1,1,1],[7,3,3,2,2,2,2,2,1,1,1,1],[7,3,3,2,2,2,2,2,2,1,1],[7,3,3,2,2,2,2,2,2,2],[7,3,3,3,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,3,2,1,1,1,1,1,1,1,1,1],[7,3,3,3,2,2,1,1,1,1,1,1,1],[7,3,3,3,2,2,2,1,1,1,1,1],[7,3,3,3,2,2,2,2,1,1,1],[7,3,3,3,2,2,2,2,2,1],[7,3,3,3,3,1,1,1,1,1,1,1,1],[7,3,3,3,3,2,1,1,1,1,1,1],[7,3,3,3,3,2,2,1,1,1,1]]
theorem src93 : rows93.all sourceCheck = true := by
  simp only [rows93,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134173248,by decide +kernel,pass133517888,by decide +kernel,pass123032128,by decide +kernel,pass134189632,by decide +kernel,pass133861952,by decide +kernel,pass128619072,by decide +kernel,pass133993024,by decide +kernel,pass131371584⟩
theorem norm93 : (rows93.map (sourceTerm 27 X)).sum = (19772124265817025822720000 : ℤ) := by decide +kernel
theorem pos93 : (rows93.map (finiteEnergyTerm 27 X true)).sum = (40580482635332498029829898240000 : ℤ) := by decide +kernel
theorem neg93 : (rows93.map (finiteEnergyTerm 27 X false)).sum = (39001685683052724048986849280000 : ℤ) := by decide +kernel

def rows94 : List (List ℕ) := [[7,3,3,3,3,2,2,2,1,1],[7,3,3,3,3,2,2,2,2],[7,3,3,3,3,3,1,1,1,1,1],[7,3,3,3,3,3,2,1,1,1],[7,3,3,3,3,3,2,2,1],[7,3,3,3,3,3,3,1,1],[7,3,3,3,3,3,3,2],[7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,2,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,2,2,1,1,1,1,1,1,1,1],[7,4,2,2,2,2,2,1,1,1,1,1,1],[7,4,2,2,2,2,2,2,1,1,1,1],[7,4,2,2,2,2,2,2,2,1,1],[7,4,2,2,2,2,2,2,2,2]]
theorem src94 : rows94.all sourceCheck = true := by
  simp only [rows94,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass89428544,pass132420160,by decide +kernel,pass111448640,pass119837248,by decide +kernel,by decide +kernel,pass134214720,by decide +kernel,pass134173760,by decide +kernel,pass133518400,by decide +kernel,pass123032640,by decide +kernel⟩
theorem norm94 : (rows94.map (sourceTerm 27 X)).sum = (156864167294384494264320000 : ℤ) := by decide +kernel
theorem pos94 : (rows94.map (finiteEnergyTerm 27 X true)).sum = (358508865151991132144892106260480000 : ℤ) := by decide +kernel
theorem neg94 : (rows94.map (finiteEnergyTerm 27 X false)).sum = (356968027033625004034433281966080000 : ℤ) := by decide +kernel

def rows95 : List (List ℕ) := [[7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,2,1,1,1,1,1,1,1,1,1],[7,4,3,2,2,2,1,1,1,1,1,1,1],[7,4,3,2,2,2,2,1,1,1,1,1],[7,4,3,2,2,2,2,2,1,1,1],[7,4,3,2,2,2,2,2,2,1],[7,4,3,3,1,1,1,1,1,1,1,1,1,1],[7,4,3,3,2,1,1,1,1,1,1,1,1],[7,4,3,3,2,2,1,1,1,1,1,1],[7,4,3,3,2,2,2,1,1,1,1],[7,4,3,3,2,2,2,2,1,1],[7,4,3,3,2,2,2,2,2],[7,4,3,3,3,1,1,1,1,1,1,1],[7,4,3,3,3,2,1,1,1,1,1],[7,4,3,3,3,2,2,1,1,1]]
theorem src95 : rows95.all sourceCheck = true := by
  simp only [rows95,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134194240,by decide +kernel,pass133866560,by decide +kernel,pass128623680,by decide +kernel,by decide +kernel,pass134030400,by decide +kernel,pass131408960,by decide +kernel,pass89465920,by decide +kernel,pass132719680,by decide +kernel⟩
theorem norm95 : (rows95.map (sourceTerm 27 X)).sum = (30182845066856278917120000 : ℤ) := by decide +kernel
theorem pos95 : (rows95.map (finiteEnergyTerm 27 X true)).sum = (6383987123547735142813532160000 : ℤ) := by decide +kernel
theorem neg95 : (rows95.map (finiteEnergyTerm 27 X false)).sum = (5379987525824533446664519680000 : ℤ) := by decide +kernel

#print axioms neg95
end
end KiwiLean.S0047.FiniteAtlas27
