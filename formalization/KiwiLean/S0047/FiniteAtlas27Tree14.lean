import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree13

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x10532 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,3,3,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x10532 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,3,3,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x84260 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,3,3,2] = (-5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([5,2,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10532,node16208x10532,by simp⟩

theorem node959632x674084 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,3,3,2] = (-5 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x84260,by simp⟩

theorem node2026x1316 : directEndpoint [2,2,2,1,1,1,1,1] [3,3,3,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x1316 : directEndpoint [4,1,1,1,1,1,1,1] [3,3,3,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x1316 : directEndpoint [4,3,2,1,1] [3,3,3,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x10532 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,3,3,2] = (8 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-2),([4,1,1,1,1,1,1,1],-3),([4,3,2,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1316,node2040x1316,node1864x1316,by simp⟩

theorem node120136x84260 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,3,3,2] = (10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([4,3,2,1,1,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10532,node16200x10532,by simp⟩

theorem node14864x10532 : directEndpoint [5,5,2,1,1] [3,3,3,3,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x84260 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,3,3,2] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],8),([5,2,2,1,1,1,1,1],-3),([5,5,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x10532,node16208x10532,node14864x10532,by simp⟩

theorem node961040x674084 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,3,3,3,3,2] = (-30 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],10),([5,2,2,2,2,2,1,1],-5),([5,5,2,1,1,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x84260,node120144x84260,node129552x84260,by simp⟩

theorem node7676432x5392676 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,3,3,3,3,2] = (35 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-5),([5,5,2,2,2,2,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x674084,node961040x674084,by simp⟩

theorem node14976x10532 : directEndpoint [8,2,2,1,1] [3,3,3,3,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x84260 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,3,3,2] = (-4 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-3),([8,2,2,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x10532,node14976x10532,by simp⟩

theorem node961152x674084 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,3,3,3,3,2] = (-9 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-5),([8,2,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x84260,node129664x84260,by simp⟩

theorem node7677056x5392676 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,3,3,3,3,2] = (-14 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-5),([8,2,2,2,2,2,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x674084,node961152x674084,by simp⟩

theorem node130176x84260 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,3,3,2] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x84260 : directEndpoint [8,6,1,1,1] [3,3,3,3,3,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x674084 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,3,3,3,3,2] = (9 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],4),([8,6,1,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x84260,node123008x84260,by simp⟩

theorem node925824x674084 : directEndpoint [8,6,4,1,1] [3,3,3,3,3,3,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x5392676 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,3,3,3,3,2] = (14 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],9),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x674084,node925824x674084,by simp⟩

theorem node87168x84260 : directEndpoint [8,3,2,2,2] [3,3,3,3,3,2] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x84260 : directEndpoint [8,6,2,1] [3,3,3,3,3,2] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x674084 : directEndpoint [8,6,2,2,2] [3,3,3,3,3,3,2] = (30 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],15),([8,6,1,1,1],5),([8,6,2,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x84260,node123008x84260,node106624x84260,by simp⟩

theorem node5382272x5392676 : directEndpoint [8,6,4,3,2] [3,3,3,3,3,3,3,2] = (-35 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],30),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x674084,node925824x674084,by simp⟩

theorem node122822784x86282824 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,3,3,3,3,2] = (-42 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],35),([8,3,3,3,2,2,1,1],-14),([8,6,4,1,1,1,1,1],14),([8,6,4,3,2],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x5392676,node7677056x5392676,node8265856x5392676,node5382272x5392676,by simp⟩

theorem pass86282824 : sourceCheck [4,3,3,3,3,3,3,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86282824]
  decide +kernel

theorem node7676432x8388520 : directEndpoint [5,5,4,3,2,2,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (360360 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],330876),([5,5,4,1,1,1,1,1],-30576),([5,5,4,3,2],60060)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524282,node516624x524282,node336400x524282,by simp⟩

theorem node7677056x8388520 : directEndpoint [8,3,3,3,2,2,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (104104 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],330876),([8,3,3,1,1,1,1,1],-196196),([8,3,3,3,2],-30576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524282,node517248x524282,node337024x524282,by simp⟩

theorem node8265856x8388520 : directEndpoint [8,6,4,1,1,1,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-104104 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-30576),([8,3,3,1,1,1,1,1],-196196),([8,6,4,1],330876)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524282,node517248x524282,node401536x524282,by simp⟩

theorem node5382272x8388520 : directEndpoint [8,6,4,3,2] [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-360360 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],60060),([8,3,3,3,2],-30576),([8,6,4,1],330876)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524282,node337024x524282,node401536x524282,by simp⟩

theorem node122822784x134216328 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-928928 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],360360),([8,3,3,3,2,2,1,1],104104),([8,6,4,1,1,1,1,1],-104104),([8,6,4,3,2],-360360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8388520,node7677056x8388520,node8265856x8388520,node5382272x8388520,by simp⟩

theorem pass134216328 : sourceCheck [4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134216328]
  decide +kernel

theorem node7676432x8387240 : directEndpoint [5,5,4,3,2,2,1,1] [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (14344 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],9684),([5,5,4,1,1,1,1,1],3472),([5,5,4,3,2],1188)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524202,node516624x524202,node336400x524202,by simp⟩

theorem node7677056x8387240 : directEndpoint [8,3,3,3,2,2,1,1] [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (19624 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],9684),([8,3,3,1,1,1,1,1],6468),([8,3,3,3,2],3472)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524202,node517248x524202,node337024x524202,by simp⟩

theorem node8265856x8387240 : directEndpoint [8,6,4,1,1,1,1,1] [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-19624 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],3472),([8,3,3,1,1,1,1,1],6468),([8,6,4,1],9684)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524202,node517248x524202,node401536x524202,by simp⟩

theorem node5382272x8387240 : directEndpoint [8,6,4,3,2] [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-14344 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],1188),([8,3,3,3,2],3472),([8,6,4,1],9684)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524202,node337024x524202,node401536x524202,by simp⟩

theorem node122822784x134195848 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-67936 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],14344),([8,3,3,3,2,2,1,1],19624),([8,6,4,1,1,1,1,1],-19624),([8,6,4,3,2],-14344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8387240,node7677056x8387240,node8265856x8387240,node5382272x8387240,by simp⟩

theorem pass134195848 : sourceCheck [4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195848]
  decide +kernel

theorem node7676432x8366760 : directEndpoint [5,5,4,3,2,2,1,1] [4,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-760 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-180),([5,5,4,1,1,1,1,1],-560),([5,5,4,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x522922,node516624x522922,node336400x522922,by simp⟩

theorem node7677056x8366760 : directEndpoint [8,3,3,3,2,2,1,1] [4,2,2,2,2,2,2,1,1,1,1,1,1,1] = (520 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-180),([8,3,3,1,1,1,1,1],1260),([8,3,3,3,2],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x522922,node517248x522922,node337024x522922,by simp⟩

theorem node8265856x8366760 : directEndpoint [8,6,4,1,1,1,1,1] [4,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-520 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-560),([8,3,3,1,1,1,1,1],1260),([8,6,4,1],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x522922,node517248x522922,node401536x522922,by simp⟩

theorem node5382272x8366760 : directEndpoint [8,6,4,3,2] [4,2,2,2,2,2,2,1,1,1,1,1,1,1] = (760 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-20),([8,3,3,3,2],-560),([8,6,4,1],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x522922,node337024x522922,node401536x522922,by simp⟩

theorem node122822784x133868168 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,2,2,2,2,2,2,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-760),([8,3,3,3,2,2,1,1],520),([8,6,4,1,1,1,1,1],-520),([8,6,4,3,2],760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8366760,node7677056x8366760,node8265856x8366760,node5382272x8366760,by simp⟩

theorem pass133868168 : sourceCheck [4,4,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133868168]
  decide +kernel

theorem node7676432x8039080 : directEndpoint [5,5,4,3,2,2,1,1] [4,2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],420),([5,5,4,1,1,1,1,1],-560),([5,5,4,3,2],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x502442,node516624x502442,node336400x502442,by simp⟩

theorem node7677056x8039080 : directEndpoint [8,3,3,3,2,2,1,1] [4,2,2,2,2,2,2,2,2,1,1,1] = (-1400 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],420),([8,3,3,1,1,1,1,1],-1260),([8,3,3,3,2],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x502442,node517248x502442,node337024x502442,by simp⟩

theorem node8265856x8039080 : directEndpoint [8,6,4,1,1,1,1,1] [4,2,2,2,2,2,2,2,2,1,1,1] = (1400 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-560),([8,3,3,1,1,1,1,1],-1260),([8,6,4,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x502442,node517248x502442,node401536x502442,by simp⟩

theorem node5382272x8039080 : directEndpoint [8,6,4,3,2] [4,2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-140),([8,3,3,3,2],-560),([8,6,4,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x502442,node337024x502442,node401536x502442,by simp⟩

theorem node122822784x128625288 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,2,2,2,2,2,2,2,2,1,1,1] = (3360 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-280),([8,3,3,3,2,2,1,1],-1400),([8,6,4,1,1,1,1,1],1400),([8,6,4,3,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8039080,node7677056x8039080,node8265856x8039080,node5382272x8039080,by simp⟩

theorem pass128625288 : sourceCheck [4,4,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128625288]
  decide +kernel

#print axioms pass128625288
end
end KiwiLean.S0047.FiniteAtlas27
