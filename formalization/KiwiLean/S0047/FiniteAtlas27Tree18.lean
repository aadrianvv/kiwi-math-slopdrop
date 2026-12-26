import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree17

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node479816x518824 : directEndpoint [4,3,3,3,2,2,1,1] [4,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],60),([4,3,3,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32426,node21064x32426,by simp⟩

theorem node516624x518824 : directEndpoint [5,5,4,1,1,1,1,1] [4,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],60),([5,3,2,1,1,1,1,1],40),([5,5,4,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32426,node32400x32426,node25104x32426,by simp⟩

theorem node336400x518824 : directEndpoint [5,5,4,3,2] [4,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-20),([5,5,4,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32426,node25104x32426,by simp⟩

theorem node7676432x8301192 : directEndpoint [5,5,4,3,2,2,1,1] [4,4,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],40),([5,5,4,1,1,1,1,1],0),([5,5,4,3,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x518824,node516624x518824,node336400x518824,by simp⟩

theorem node517248x518824 : directEndpoint [8,3,3,1,1,1,1,1] [4,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],60),([8,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32426,node25728x32426,by simp⟩

theorem node337024x518824 : directEndpoint [8,3,3,3,2] [4,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-20),([8,3,2,1,1],-40),([8,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32426,node29824x32426,node25728x32426,by simp⟩

theorem node7677056x8301192 : directEndpoint [8,3,3,3,2,2,1,1] [4,4,2,2,2,2,2,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],40),([8,3,3,1,1,1,1,1],120),([8,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x518824,node517248x518824,node337024x518824,by simp⟩

theorem node401536x518824 : directEndpoint [8,6,4,1] [4,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],20),([8,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32426,node25728x32426,by simp⟩

theorem node8265856x8301192 : directEndpoint [8,6,4,1,1,1,1,1] [4,4,2,2,2,2,2,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],0),([8,3,3,1,1,1,1,1],120),([8,6,4,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x518824,node517248x518824,node401536x518824,by simp⟩

theorem node5382272x8301192 : directEndpoint [8,6,4,3,2] [4,4,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-40),([8,3,3,3,2],0),([8,6,4,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x518824,node337024x518824,node401536x518824,by simp⟩

theorem node122822784x132819080 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,4,2,2,2,2,2,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],0),([8,3,3,3,2,2,1,1],160),([8,6,4,1,1,1,1,1],-160),([8,6,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8301192,node7677056x8301192,node8265856x8301192,node5382272x8301192,by simp⟩

theorem pass132819080 : sourceCheck [4,4,4,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819080]
  decide +kernel

theorem node32328x32756 : directEndpoint [4,3,3,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21064x32756 : directEndpoint [4,3,3,3,2] [3,2,1,1,1,1,1,1,1,1,1,1] = (27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node479816x524104 : directEndpoint [4,3,3,3,2,2,1,1] [4,3,2,1,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],63),([4,3,3,3,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32756,node21064x32756,by simp⟩

theorem node32400x32756 : directEndpoint [5,3,2,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25104x32756 : directEndpoint [5,5,4,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x524104 : directEndpoint [5,5,4,1,1,1,1,1] [4,3,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],63),([5,3,2,1,1,1,1,1],90),([5,5,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32756,node32400x32756,node25104x32756,by simp⟩

theorem node336400x524104 : directEndpoint [5,5,4,3,2] [4,3,2,1,1,1,1,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],27),([5,5,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32756,node25104x32756,by simp⟩

theorem node7676432x8385672 : directEndpoint [5,5,4,3,2,2,1,1] [4,4,3,2,1,1,1,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],90),([5,5,4,1,1,1,1,1],0),([5,5,4,3,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524104,node516624x524104,node336400x524104,by simp⟩

theorem node25728x32756 : directEndpoint [8,3,3,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x524104 : directEndpoint [8,3,3,1,1,1,1,1] [4,3,2,1,1,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],63),([8,3,3,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32756,node25728x32756,by simp⟩

theorem node29824x32756 : directEndpoint [8,3,2,1,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x524104 : directEndpoint [8,3,3,3,2] [4,3,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],27),([8,3,2,1,1],-90),([8,3,3,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32756,node29824x32756,node25728x32756,by simp⟩

theorem node7677056x8385672 : directEndpoint [8,3,3,3,2,2,1,1] [4,4,3,2,1,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],90),([8,3,3,1,1,1,1,1],126),([8,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524104,node517248x524104,node337024x524104,by simp⟩

theorem node401536x524104 : directEndpoint [8,6,4,1] [4,3,2,1,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8385672 : directEndpoint [8,6,4,1,1,1,1,1] [4,4,3,2,1,1,1,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],0),([8,3,3,1,1,1,1,1],126),([8,6,4,1],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524104,node517248x524104,node401536x524104,by simp⟩

theorem node5382272x8385672 : directEndpoint [8,6,4,3,2] [4,4,3,2,1,1,1,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],54),([8,3,3,3,2],0),([8,6,4,1],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524104,node337024x524104,node401536x524104,by simp⟩

theorem node122822784x134170760 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,4,3,2,1,1,1,1,1,1,1,1,1,1] = (-720 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],144),([8,3,3,3,2,2,1,1],216),([8,6,4,1,1,1,1,1],-216),([8,6,4,3,2],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8385672,node7677056x8385672,node8265856x8385672,node5382272x8385672,by simp⟩

theorem pass134170760 : sourceCheck [4,4,4,3,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134170760]
  decide +kernel

theorem node32328x32596 : directEndpoint [4,3,3,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1] = (-33 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21064x32596 : directEndpoint [4,3,3,3,2] [3,2,2,2,1,1,1,1,1,1] = (27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node479816x521544 : directEndpoint [4,3,3,3,2,2,1,1] [4,3,2,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-33),([4,3,3,3,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32596,node21064x32596,by simp⟩

theorem node32400x32596 : directEndpoint [5,3,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1] = (-22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25104x32596 : directEndpoint [5,5,4,1] [3,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x521544 : directEndpoint [5,5,4,1,1,1,1,1] [4,3,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-33),([5,3,2,1,1,1,1,1],-22),([5,5,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32596,node32400x32596,node25104x32596,by simp⟩

theorem node336400x521544 : directEndpoint [5,5,4,3,2] [4,3,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],27),([5,5,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32596,node25104x32596,by simp⟩

theorem node7676432x8344712 : directEndpoint [5,5,4,3,2,2,1,1] [4,4,3,2,2,2,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-6),([5,5,4,1,1,1,1,1],16),([5,5,4,3,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x521544,node516624x521544,node336400x521544,by simp⟩

theorem node25728x32596 : directEndpoint [8,3,3,1] [3,2,2,2,1,1,1,1,1,1] = (33 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x521544 : directEndpoint [8,3,3,1,1,1,1,1] [4,3,2,2,2,1,1,1,1,1,1] = (-66 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],-33),([8,3,3,1],33)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x32596,node25728x32596,by simp⟩

theorem node29824x32596 : directEndpoint [8,3,2,1,1] [3,2,2,2,1,1,1,1,1,1] = (22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x521544 : directEndpoint [8,3,3,3,2] [4,3,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],27),([8,3,2,1,1],22),([8,3,3,1],33)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32596,node29824x32596,node25728x32596,by simp⟩

theorem node7677056x8344712 : directEndpoint [8,3,3,3,2,2,1,1] [4,4,3,2,2,2,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-6),([8,3,3,1,1,1,1,1],-66),([8,3,3,3,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x521544,node517248x521544,node337024x521544,by simp⟩

theorem node401536x521544 : directEndpoint [8,6,4,1] [4,3,2,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8344712 : directEndpoint [8,6,4,1,1,1,1,1] [4,4,3,2,2,2,1,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],16),([8,3,3,1,1,1,1,1],-66),([8,6,4,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x521544,node517248x521544,node401536x521544,by simp⟩

theorem node5382272x8344712 : directEndpoint [8,6,4,3,2] [4,4,3,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],54),([8,3,3,3,2],16),([8,6,4,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x521544,node337024x521544,node401536x521544,by simp⟩

theorem node122822784x133515400 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,4,3,2,2,2,1,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],64),([8,3,3,3,2,2,1,1],-56),([8,6,4,1,1,1,1,1],56),([8,6,4,3,2],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8344712,node7677056x8344712,node8265856x8344712,node5382272x8344712,by simp⟩

theorem pass133515400 : sourceCheck [4,4,4,3,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133515400]
  decide +kernel

theorem node32328x30036 : directEndpoint [4,3,3,1,1,1,1,1] [3,2,2,2,2,2,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21064x30036 : directEndpoint [4,3,3,3,2] [3,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node479816x480584 : directEndpoint [4,3,3,3,2,2,1,1] [4,3,2,2,2,2,2,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],15),([4,3,3,3,2],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x30036,node21064x30036,by simp⟩

theorem node32400x30036 : directEndpoint [5,3,2,1,1,1,1,1] [3,2,2,2,2,2,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25104x30036 : directEndpoint [5,5,4,1] [3,2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x480584 : directEndpoint [5,5,4,1,1,1,1,1] [4,3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],15),([5,3,2,1,1,1,1,1],10),([5,5,4,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x30036,node32400x30036,node25104x30036,by simp⟩

theorem node336400x480584 : directEndpoint [5,5,4,3,2] [4,3,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-5),([5,5,4,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x30036,node25104x30036,by simp⟩

theorem node7676432x7689352 : directEndpoint [5,5,4,3,2,2,1,1] [4,4,3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],10),([5,5,4,1,1,1,1,1],0),([5,5,4,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x480584,node516624x480584,node336400x480584,by simp⟩

theorem node25728x30036 : directEndpoint [8,3,3,1] [3,2,2,2,2,2,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x480584 : directEndpoint [8,3,3,1,1,1,1,1] [4,3,2,2,2,2,2,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1,1],15),([8,3,3,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32328x30036,node25728x30036,by simp⟩

theorem node29824x30036 : directEndpoint [8,3,2,1,1] [3,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x480584 : directEndpoint [8,3,3,3,2] [4,3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-5),([8,3,2,1,1],-10),([8,3,3,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x30036,node29824x30036,node25728x30036,by simp⟩

theorem node7677056x7689352 : directEndpoint [8,3,3,3,2,2,1,1] [4,4,3,2,2,2,2,2,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],10),([8,3,3,1,1,1,1,1],30),([8,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x480584,node517248x480584,node337024x480584,by simp⟩

theorem node401536x480584 : directEndpoint [8,6,4,1] [4,3,2,2,2,2,2,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x7689352 : directEndpoint [8,6,4,1,1,1,1,1] [4,4,3,2,2,2,2,2,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],0),([8,3,3,1,1,1,1,1],30),([8,6,4,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x480584,node517248x480584,node401536x480584,by simp⟩

theorem node5382272x7689352 : directEndpoint [8,6,4,3,2] [4,4,3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-10),([8,3,3,3,2],0),([8,6,4,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x480584,node337024x480584,node401536x480584,by simp⟩

theorem node122822784x123029640 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,4,3,2,2,2,2,2,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],0),([8,3,3,3,2,2,1,1],40),([8,6,4,1,1,1,1,1],-40),([8,6,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x7689352,node7677056x7689352,node8265856x7689352,node5382272x7689352,by simp⟩

theorem pass123029640 : sourceCheck [4,4,4,3,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123029640]
  decide +kernel

theorem node64784x65534 : directEndpoint [5,4,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-48048 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x65534 : directEndpoint [5,4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6006 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262138 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-42042),([5,4,2,1,1,1,1,1],-48048),([5,4,4,1,1,1],-6006)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65534,node64784x65534,node61712x65534,by simp⟩

theorem node37136x65534 : directEndpoint [5,4,4,3] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6006 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node233744x262138 : directEndpoint [5,4,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (15444 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1],-27456),([5,4,4,1,1,1],-6006),([5,4,4,3],6006)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58512x65534,node61712x65534,node37136x65534,by simp⟩

theorem node1020176x1048554 : directEndpoint [5,4,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-58344 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1,1],42900),([5,4,4,1,1,1,1,1],0),([5,4,4,3,1,1],15444)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255120x262138,node258320x262138,node233744x262138,by simp⟩

theorem node168208x262138 : directEndpoint [5,4,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node692496x1048554 : directEndpoint [5,4,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-27456 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2],32032),([5,4,4,3,1,1],15444),([5,4,4,3,2],20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173200x262138,node233744x262138,node168208x262138,by simp⟩

theorem node3838224x4194218 : directEndpoint [5,4,4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (197912 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-112112),([5,4,4,3,1,1,1,1],-58344),([5,4,4,3,2,2],-27456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048554,node1020176x1048554,node692496x1048554,by simp⟩

theorem node205328x262138 : directEndpoint [5,5,4,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205344x262138 : directEndpoint [6,4,4,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (15444 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node821280x1048554 : directEndpoint [6,6,4,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27456 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],20020),([6,4,4,3,1],15444),([6,6,4,1,1],32032)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262138,node205344x262138,node231456x262138,by simp⟩

theorem node205952x262138 : directEndpoint [8,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node821376x1048554 : directEndpoint [8,4,4,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (58344 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1],15444),([8,3,3,3,1],0),([8,4,4,1,1],42900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205344x262138,node205952x262138,node231552x262138,by simp⟩

theorem node3285120x4194218 : directEndpoint [8,6,4,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (197912 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1],27456),([8,4,4,3,1],58344),([8,6,4,1,1],112112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node821280x1048554,node821376x1048554,node925824x1048554,by simp⟩

theorem node122822784x134214992 : directEndpoint [8,6,4,3,2,2,1,1] [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-395824 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],197912),([8,6,4,3,1],197912)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194218,node3285120x4194218,by simp⟩

theorem pass134214992 : sourceCheck [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134214992]
  decide +kernel

#print axioms pass134214992
end
end KiwiLean.S0047.FiniteAtlas27
