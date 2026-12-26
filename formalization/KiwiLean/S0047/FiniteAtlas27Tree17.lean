import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree16

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node479816x502052 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,3,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x62756 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x7844 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x7844 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x7844 : directEndpoint [5,5,1,1,1] [3,3,2,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x62756 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-2),([5,2,1,1,1,1,1,1],6),([5,5,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7844,node8144x7844,node7696x7844,by simp⟩

theorem node57872x62756 : directEndpoint [5,5,4,1,1] [3,3,3,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x502052 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([5,5,1,1,1,1,1,1],12),([5,5,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x62756,node65040x62756,node57872x62756,by simp⟩

theorem node42128x62756 : directEndpoint [5,3,3,3,2] [3,3,3,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x62756 : directEndpoint [5,5,2,2,2] [3,3,3,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x502052 : directEndpoint [5,5,4,3,2] [3,3,3,3,2,2,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],8),([5,5,2,2,2],8),([5,5,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x62756,node43536x62756,node57872x62756,by simp⟩

theorem node7676432x8032840 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,3,2,2,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([5,5,4,1,1,1,1,1],30),([5,5,4,3,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x502052,node516624x502052,node336400x502052,by simp⟩

theorem node65152x62756 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x62756 : directEndpoint [8,3,3,1,1] [3,3,3,2,2,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x502052 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,2,2,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([8,2,1,1,1,1,1,1],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x62756,node65152x62756,node58496x62756,by simp⟩

theorem node43648x62756 : directEndpoint [8,2,2,2,2] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x502052 : directEndpoint [8,3,3,3,2] [3,3,3,3,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],8),([8,2,2,2,2],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x62756,node43648x62756,node58496x62756,by simp⟩

theorem node7677056x8032840 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,3,2,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([8,3,3,1,1,1,1,1],-32),([8,3,3,3,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x502052,node517248x502052,node337024x502052,by simp⟩

theorem node401536x502052 : directEndpoint [8,6,4,1] [3,3,3,3,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8032840 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,3,2,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],30),([8,3,3,1,1,1,1,1],-32),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x502052,node517248x502052,node401536x502052,by simp⟩

theorem node5382272x8032840 : directEndpoint [8,6,4,3,2] [4,3,3,3,3,2,2,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-24),([8,3,3,3,2],30),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x502052,node337024x502052,node401536x502052,by simp⟩

theorem node122822784x128525448 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,3,2,2,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],6),([8,3,3,3,2,2,1,1],-2),([8,6,4,1,1,1,1,1],2),([8,6,4,3,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8032840,node7677056x8032840,node8265856x8032840,node5382272x8032840,by simp⟩

theorem pass128525448 : sourceCheck [4,4,3,3,3,3,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128525448]
  decide +kernel

theorem node479816x510244 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,3,3,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x63780 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x7972 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,3,1,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x7972 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,3,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x7972 : directEndpoint [5,5,1,1,1] [3,3,3,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x63780 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (21 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-5),([5,2,1,1,1,1,1,1],6),([5,5,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7972,node8144x7972,node7696x7972,by simp⟩

theorem node57872x63780 : directEndpoint [5,5,4,1,1] [3,3,3,3,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x510244 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,3,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([5,5,1,1,1,1,1,1],21),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x63780,node65040x63780,node57872x63780,by simp⟩

theorem node42128x63780 : directEndpoint [5,3,3,3,2] [3,3,3,3,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x63780 : directEndpoint [5,5,2,2,2] [3,3,3,3,1,1,1,1] = (32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x510244 : directEndpoint [5,5,4,3,2] [3,3,3,3,3,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([5,5,2,2,2],32),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x63780,node43536x63780,node57872x63780,by simp⟩

theorem node7676432x8163912 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,3,3,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([5,5,4,1,1,1,1,1],45),([5,5,4,3,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x510244,node516624x510244,node336400x510244,by simp⟩

theorem node65152x63780 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x63780 : directEndpoint [8,3,3,1,1] [3,3,3,3,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x510244 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,3,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([8,2,1,1,1,1,1,1],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x63780,node65152x63780,node58496x63780,by simp⟩

theorem node43648x63780 : directEndpoint [8,2,2,2,2] [3,3,3,3,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x510244 : directEndpoint [8,3,3,3,2] [3,3,3,3,3,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([8,2,2,2,2],21),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x63780,node43648x63780,node58496x63780,by simp⟩

theorem node7677056x8163912 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,3,3,1,1,1,1] = (13 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([8,3,3,1,1,1,1,1],-32),([8,3,3,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x510244,node517248x510244,node337024x510244,by simp⟩

theorem node401536x510244 : directEndpoint [8,6,4,1] [3,3,3,3,3,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8163912 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,3,3,1,1,1,1] = (-13 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],45),([8,3,3,1,1,1,1,1],-32),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x510244,node517248x510244,node401536x510244,by simp⟩

theorem node5382272x8163912 : directEndpoint [8,6,4,3,2] [4,3,3,3,3,3,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-60),([8,3,3,3,2],45),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x510244,node337024x510244,node401536x510244,by simp⟩

theorem node122822784x130622600 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,3,3,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-15),([8,3,3,3,2,2,1,1],13),([8,6,4,1,1,1,1,1],-13),([8,6,4,3,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8163912,node7677056x8163912,node8265856x8163912,node5382272x8163912,by simp⟩

theorem pass130622600 : sourceCheck [4,4,3,3,3,3,3,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130622600]
  decide +kernel

theorem node479816x346404 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,3,3,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x43300 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,2,2] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x5412 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,3,2,2] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x5412 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,3,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x5412 : directEndpoint [5,5,1,1,1] [3,3,3,2,2] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x43300 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,3,2,2] = (21 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-5),([5,2,1,1,1,1,1,1],6),([5,5,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x5412,node8144x5412,node7696x5412,by simp⟩

theorem node57872x43300 : directEndpoint [5,5,4,1,1] [3,3,3,3,2,2] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x346404 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,3,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([5,5,1,1,1,1,1,1],21),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43300,node65040x43300,node57872x43300,by simp⟩

theorem node42128x43300 : directEndpoint [5,3,3,3,2] [3,3,3,3,2,2] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x43300 : directEndpoint [5,5,2,2,2] [3,3,3,3,2,2] = (32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x346404 : directEndpoint [5,5,4,3,2] [3,3,3,3,3,2,2] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([5,5,2,2,2],32),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43300,node43536x43300,node57872x43300,by simp⟩

theorem node7676432x5542472 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,3,3,2,2] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([5,5,4,1,1,1,1,1],45),([5,5,4,3,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x346404,node516624x346404,node336400x346404,by simp⟩

theorem node65152x43300 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,3,2,2] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x43300 : directEndpoint [8,3,3,1,1] [3,3,3,3,2,2] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x346404 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,3,2,2] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([8,2,1,1,1,1,1,1],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43300,node65152x43300,node58496x43300,by simp⟩

theorem node43648x43300 : directEndpoint [8,2,2,2,2] [3,3,3,3,2,2] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x346404 : directEndpoint [8,3,3,3,2] [3,3,3,3,3,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([8,2,2,2,2],21),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43300,node43648x43300,node58496x43300,by simp⟩

theorem node7677056x5542472 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,3,3,2,2] = (13 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([8,3,3,1,1,1,1,1],-32),([8,3,3,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x346404,node517248x346404,node337024x346404,by simp⟩

theorem node401536x346404 : directEndpoint [8,6,4,1] [3,3,3,3,3,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x5542472 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,3,3,2,2] = (-13 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],45),([8,3,3,1,1,1,1,1],-32),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x346404,node517248x346404,node401536x346404,by simp⟩

theorem node5382272x5542472 : directEndpoint [8,6,4,3,2] [4,3,3,3,3,3,2,2] = (15 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-60),([8,3,3,3,2],45),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x346404,node337024x346404,node401536x346404,by simp⟩

theorem node122822784x88679560 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,3,3,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-15),([8,3,3,3,2,2,1,1],13),([8,6,4,1,1,1,1,1],-13),([8,6,4,3,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x5542472,node7677056x5542472,node8265856x5542472,node5382272x5542472,by simp⟩

theorem pass88679560 : sourceCheck [4,4,3,3,3,3,3,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88679560]
  decide +kernel

theorem node479816x411940 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,3,3,3,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x51492 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,3,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x6436 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,3,3,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x6436 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,3,3,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x6436 : directEndpoint [5,5,1,1,1] [3,3,3,3,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x51492 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,3,3,1] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],4),([5,2,1,1,1,1,1,1],-3),([5,5,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x6436,node8144x6436,node7696x6436,by simp⟩

theorem node57872x51492 : directEndpoint [5,5,4,1,1] [3,3,3,3,3,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x411940 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([5,5,1,1,1,1,1,1],-15),([5,5,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x51492,node65040x51492,node57872x51492,by simp⟩

theorem node42128x51492 : directEndpoint [5,3,3,3,2] [3,3,3,3,3,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x51492 : directEndpoint [5,5,2,2,2] [3,3,3,3,3,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x411940 : directEndpoint [5,5,4,3,2] [3,3,3,3,3,3,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-10),([5,5,2,2,2],-40),([5,5,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x51492,node43536x51492,node57872x51492,by simp⟩

theorem node7676432x6591048 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,3,3,3,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([5,5,4,1,1,1,1,1],-30),([5,5,4,3,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x411940,node516624x411940,node336400x411940,by simp⟩

theorem node65152x51492 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,3,3,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x51492 : directEndpoint [8,3,3,1,1] [3,3,3,3,3,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x411940 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,3,3,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([8,2,1,1,1,1,1,1],-6),([8,3,3,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x51492,node65152x51492,node58496x51492,by simp⟩

theorem node43648x51492 : directEndpoint [8,2,2,2,2] [3,3,3,3,3,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x411940 : directEndpoint [8,3,3,3,2] [3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-10),([8,2,2,2,2],-15),([8,3,3,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x51492,node43648x51492,node58496x51492,by simp⟩

theorem node7677056x6591048 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,3,3,3,1] = (-14 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([8,3,3,1,1,1,1,1],16),([8,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x411940,node517248x411940,node337024x411940,by simp⟩

theorem node401536x411940 : directEndpoint [8,6,4,1] [3,3,3,3,3,3,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x6591048 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,3,3,3,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-30),([8,3,3,1,1,1,1,1],16),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x411940,node517248x411940,node401536x411940,by simp⟩

theorem node5382272x6591048 : directEndpoint [8,6,4,3,2] [4,3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],60),([8,3,3,3,2],-30),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x411940,node337024x411940,node401536x411940,by simp⟩

theorem node122822784x105456776 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,3,3,3,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],30),([8,3,3,3,2,2,1,1],-14),([8,6,4,1,1,1,1,1],14),([8,6,4,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x6591048,node7677056x6591048,node8265856x6591048,node5382272x6591048,by simp⟩

theorem pass105456776 : sourceCheck [4,4,3,3,3,3,3,3,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x105456776]
  decide +kernel

theorem node479816x523944 : directEndpoint [4,3,3,3,2,2,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-168),([4,3,3,3,2],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32746,node21064x32746,by simp⟩

theorem node516624x523944 : directEndpoint [5,5,4,1,1,1,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1] = (-896 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-168),([5,3,2,1,1,1,1,1],656),([5,5,4,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32746,node32400x32746,node25104x32746,by simp⟩

theorem node336400x523944 : directEndpoint [5,5,4,3,2] [4,2,2,2,1,1,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-72),([5,5,4,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32746,node25104x32746,by simp⟩

theorem node7676432x8383112 : directEndpoint [5,5,4,3,2,2,1,1] [4,4,2,2,2,1,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-240),([5,5,4,1,1,1,1,1],-896),([5,5,4,3,2],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523944,node516624x523944,node336400x523944,by simp⟩

theorem node517248x523944 : directEndpoint [8,3,3,1,1,1,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-168),([8,3,3,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32746,node25728x32746,by simp⟩

theorem node337024x523944 : directEndpoint [8,3,3,3,2] [4,2,2,2,1,1,1,1,1,1,1,1,1] = (-896 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-72),([8,3,2,1,1],-656),([8,3,3,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32746,node29824x32746,node25728x32746,by simp⟩

theorem node7677056x8383112 : directEndpoint [8,3,3,3,2,2,1,1] [4,4,2,2,2,1,1,1,1,1,1,1,1,1] = (-1472 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-240),([8,3,3,1,1,1,1,1],-336),([8,3,3,3,2],-896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523944,node517248x523944,node337024x523944,by simp⟩

theorem node401536x523944 : directEndpoint [8,6,4,1] [4,2,2,2,1,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],72),([8,3,3,1],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32746,node25728x32746,by simp⟩

theorem node8265856x8383112 : directEndpoint [8,6,4,1,1,1,1,1] [4,4,2,2,2,1,1,1,1,1,1,1,1,1] = (1472 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-896),([8,3,3,1,1,1,1,1],-336),([8,6,4,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x523944,node517248x523944,node401536x523944,by simp⟩

theorem node5382272x8383112 : directEndpoint [8,6,4,3,2] [4,4,2,2,2,1,1,1,1,1,1,1,1,1] = (1280 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-144),([8,3,3,3,2],-896),([8,6,4,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x523944,node337024x523944,node401536x523944,by simp⟩

theorem node122822784x134129800 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,4,2,2,2,1,1,1,1,1,1,1,1,1] = (5504 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-1280),([8,3,3,3,2,2,1,1],-1472),([8,6,4,1,1,1,1,1],1472),([8,6,4,3,2],1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8383112,node7677056x8383112,node8265856x8383112,node5382272x8383112,by simp⟩

theorem pass134129800 : sourceCheck [4,4,4,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134129800]
  decide +kernel

#print axioms pass134129800
end
end KiwiLean.S0047.FiniteAtlas27
