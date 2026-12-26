import KiwiLean.S0047.FiniteAtlas27Source7
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node122822784x134217632 : directEndpoint [8,6,4,3,2,2,1,1] [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-13302432 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6651216),([8,6,2,1,1,1,1,1],6651216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097150,node2072704x2097150,by simp⟩

theorem pass134217632 : sourceCheck [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134217632]
  decide +kernel

theorem node122822784x134216352 : directEndpoint [8,6,4,3,2,2,1,1] [6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (979264 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],489632),([8,6,2,1,1,1,1,1],-489632)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097130,node2072704x2097130,by simp⟩

theorem pass134216352 : sourceCheck [6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134216352]
  decide +kernel

theorem node259200x262142 : directEndpoint [8,3,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2097140 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-600600 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-600600),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x262142,node259200x262142,by simp⟩

theorem node2072704x2097140 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (600600 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134216992 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1201200 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-600600),([8,6,2,1,1,1,1,1],600600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097140,node2072704x2097140,by simp⟩

theorem pass134216992 : sourceCheck [6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134216992]
  decide +kernel

theorem node64800x65530 : directEndpoint [6,3,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5632 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node62592x65530 : directEndpoint [8,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5632 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x262122 : directEndpoint [8,3,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,2,1,1,1,1,1],-5632),([8,3,2,1,1,1],-5632)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64800x65530,node62592x65530,by simp⟩

theorem node1922176x2096980 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-880 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-880),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x262122,node259200x262122,by simp⟩

theorem node2072704x2096980 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (880 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],880)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x262122,node237696x262122,by simp⟩

theorem node122822784x134206752 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1760 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-880),([8,6,2,1,1,1,1,1],880)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096980,node2072704x2096980,by simp⟩

theorem pass134206752 : sourceCheck [6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134206752]
  decide +kernel

theorem node29824x32766 : directEndpoint [8,3,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (17160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x262132 : directEndpoint [8,3,2,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-17160),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],17160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32766,node32640x32766,node29824x32766,by simp⟩

theorem node1922176x2097060 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-17160 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-17160),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x262132,node259200x262132,by simp⟩

theorem node2072704x2097060 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (17160 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],17160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x262132,node237696x262132,by simp⟩

theorem node122822784x134211872 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-34320 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-17160),([8,6,2,1,1,1,1,1],17160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097060,node2072704x2097060,by simp⟩

theorem pass134211872 : sourceCheck [6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134211872]
  decide +kernel

theorem node259200x261972 : directEndpoint [8,3,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],656),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-656)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32746,node32640x32746,node29824x32746,by simp⟩

theorem node1922176x2095780 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1] = (656 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],656),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x261972,node259200x261972,by simp⟩

theorem node2072704x2095780 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1] = (-656 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-656)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x261972,node237696x261972,by simp⟩

theorem node122822784x134129952 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,2,2,2,1,1,1,1,1,1,1,1,1] = (1312 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],656),([8,6,2,1,1,1,1,1],-656)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095780,node2072704x2095780,by simp⟩

theorem pass134129952 : sourceCheck [6,3,3,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134129952]
  decide +kernel

theorem node259200x259412 : directEndpoint [8,3,2,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],40),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32426,node32640x32426,node29824x32426,by simp⟩

theorem node1922176x2075300 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],40),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x259412,node259200x259412,by simp⟩

theorem node2072704x2075300 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x259412,node237696x259412,by simp⟩

theorem node122822784x132819232 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,2,2,2,2,2,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],40),([8,6,2,1,1,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2075300,node2072704x2075300,by simp⟩

theorem pass132819232 : sourceCheck [6,3,3,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819232]
  decide +kernel

theorem node32640x32756 : directEndpoint [8,1,1,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x262052 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],90),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32756,node32640x32756,node29824x32756,by simp⟩

theorem node1922176x2096420 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],90),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x262052,node259200x262052,by simp⟩

theorem node2072704x2096420 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x262052,node237696x262052,by simp⟩

theorem node122822784x134170912 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,2,1,1,1,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],90),([8,6,2,1,1,1,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096420,node2072704x2096420,by simp⟩

theorem pass134170912 : sourceCheck [6,3,3,3,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134170912]
  decide +kernel

theorem node32640x32596 : directEndpoint [8,1,1,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x260772 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-22),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32596,node32640x32596,node29824x32596,by simp⟩

theorem node1922176x2086180 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,2,2,2,1,1,1,1,1,1] = (-22 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-22),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x260772,node259200x260772,by simp⟩

theorem node2072704x2086180 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,2,2,2,1,1,1,1,1,1] = (22 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x260772,node237696x260772,by simp⟩

theorem node122822784x133515552 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,2,2,2,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-22),([8,6,2,1,1,1,1,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2086180,node2072704x2086180,by simp⟩

theorem pass133515552 : sourceCheck [6,3,3,3,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133515552]
  decide +kernel

theorem node32640x30036 : directEndpoint [8,1,1,1,1,1,1,1] [3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x240292 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],10),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x30036,node32640x30036,node29824x30036,by simp⟩

theorem node1922176x1922340 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,2,2,2,2,2,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],10),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x240292,node259200x240292,by simp⟩

theorem node2072704x1922340 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x240292,node237696x240292,by simp⟩

theorem node122822784x123029792 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,2,2,2,2,2,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],10),([8,6,2,1,1,1,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1922340,node2072704x1922340,by simp⟩

theorem pass123029792 : sourceCheck [6,3,3,3,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123029792]
  decide +kernel

theorem node32640x32676 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x261412 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],6),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32676,node32640x32676,node29824x32676,by simp⟩

theorem node1922176x2091300 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,3,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],6),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x261412,node259200x261412,by simp⟩

theorem node2072704x2091300 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,3,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x261412,node237696x261412,by simp⟩

theorem node122822784x133843232 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,3,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],6),([8,6,2,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2091300,node2072704x2091300,by simp⟩

theorem pass133843232 : sourceCheck [6,3,3,3,3,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133843232]
  decide +kernel

theorem node32640x31396 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,2,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x251172 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,3,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],2),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31396,node32640x31396,node29824x31396,by simp⟩

theorem node1922176x2009380 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,3,2,2,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],2),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x251172,node259200x251172,by simp⟩

theorem node2072704x2009380 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,3,2,2,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x251172,node237696x251172,by simp⟩

theorem node122822784x128600352 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,3,2,2,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2009380,node2072704x2009380,by simp⟩

theorem pass128600352 : sourceCheck [6,3,3,3,3,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128600352]
  decide +kernel

theorem node32640x32036 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,3,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x256292 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,3,3,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],3),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32036,node32640x32036,node29824x32036,by simp⟩

theorem node1922176x2050340 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,3,3,2,1,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],3),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x256292,node259200x256292,by simp⟩

theorem node2072704x2050340 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,3,3,2,1,1,1,1] = (-3 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x256292,node237696x256292,by simp⟩

theorem node122822784x131221792 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,3,3,2,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],3),([8,6,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2050340,node2072704x2050340,by simp⟩

theorem pass131221792 : sourceCheck [6,3,3,3,3,3,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131221792]
  decide +kernel

theorem node32640x21796 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,3,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x174372 : directEndpoint [8,3,2,1,1,1,1,1] [3,3,3,3,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-1),([8,1,1,1,1,1,1,1],0),([8,3,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21796,node32640x21796,node29824x21796,by simp⟩

theorem node1922176x1394980 : directEndpoint [8,3,2,2,2,2,1,1] [3,3,3,3,3,2,2,2] = (-1 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-1),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x174372,node259200x174372,by simp⟩

theorem node2072704x1394980 : directEndpoint [8,6,2,1,1,1,1,1] [3,3,3,3,3,2,2,2] = (1 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x174372,node237696x174372,by simp⟩

theorem node122822784x89278752 : directEndpoint [8,6,4,3,2,2,1,1] [6,3,3,3,3,3,2,2,2] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1394980,node2072704x1394980,by simp⟩

theorem pass89278752 : sourceCheck [6,3,3,3,3,3,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89278752]
  decide +kernel

theorem node1922176x2097064 : directEndpoint [8,3,2,2,2,2,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (34320 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],29380),([8,3,1,1,1,1,1,1],-10868),([8,3,2,2,2],-5928)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131066,node130176x131066,node87168x131066,by simp⟩

theorem node2072704x2097064 : directEndpoint [8,6,2,1,1,1,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-34320 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-5928),([8,2,2,1,1,1,1,1],-10868),([8,6,2,1],29380)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131066,node129664x131066,node106624x131066,by simp⟩

theorem node122822784x134212128 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (68640 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],34320),([8,6,2,1,1,1,1,1],-34320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097064,node2072704x2097064,by simp⟩

theorem pass134212128 : sourceCheck [6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134212128]
  decide +kernel

theorem node120136x131068 : directEndpoint [4,3,2,2,2,2,1,1] [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (22295 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x131068 : directEndpoint [8,3,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29029 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x131068 : directEndpoint [8,3,2,2,2] [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (26754 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2097096 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],22295),([8,3,1,1,1,1,1,1],29029),([8,3,2,2,2],26754)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131068,node130176x131068,node87168x131068,by simp⟩

theorem node129552x131068 : directEndpoint [5,5,2,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (26754 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x131068 : directEndpoint [8,2,2,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29029 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x131068 : directEndpoint [8,6,2,1] [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (22295 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2097096 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20020 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],26754),([8,2,2,1,1,1,1,1],29029),([8,6,2,1],22295)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131068,node129664x131068,node106624x131068,by simp⟩

theorem node122822784x134214176 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (40040 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],20020),([8,6,2,1,1,1,1,1],-20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097096,node2072704x2097096,by simp⟩

theorem pass134214176 : sourceCheck [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134214176]
  decide +kernel

theorem node16200x16378 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (768 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x131028 : directEndpoint [4,3,2,2,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (595 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],173),([4,3,2,1,1,1,1,1],768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16378,node16200x16378,by simp⟩

theorem node130176x131028 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-23 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],-98),([8,3,1,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x16378,node15488x16378,by simp⟩

theorem node13440x16378 : directEndpoint [8,3,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (768 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x131028 : directEndpoint [8,3,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-798 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-105),([8,3,1,1,1],75),([8,3,2,1],768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16378,node15488x16378,node13440x16378,by simp⟩

theorem node1922176x2096456 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],595),([8,3,1,1,1,1,1,1],-23),([8,3,2,2,2],-798)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131028,node130176x131028,node87168x131028,by simp⟩

theorem node129552x131028 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-798 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],768),([5,2,2,1,1,1,1,1],75),([5,5,2,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16378,node16208x16378,node14864x16378,by simp⟩

theorem node129664x131028 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-23 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],75),([8,2,2,1,1],-98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16378,node14976x16378,by simp⟩

theorem node106624x131028 : directEndpoint [8,6,2,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (595 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096456 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,2,2,1,1,1,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-798),([8,2,2,1,1,1,1,1],-23),([8,6,2,1],595)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131028,node129664x131028,node106624x131028,by simp⟩

theorem node122822784x134173216 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-360 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-180),([8,6,2,1,1,1,1,1],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096456,node2072704x2096456,by simp⟩

theorem pass134173216 : sourceCheck [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173216]
  decide +kernel

theorem node16200x16298 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x130388 : directEndpoint [4,3,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (-33 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],33),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16298,node16200x16298,by simp⟩

theorem node130176x130388 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (-83 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],14),([8,3,1,1,1],-97)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x16298,node15488x16298,by simp⟩

theorem node13440x16298 : directEndpoint [8,3,2,1] [2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130388 : directEndpoint [8,3,2,2,2] [3,2,2,2,2,1,1,1,1,1,1] = (-78 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],19),([8,3,1,1,1],-97),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16298,node15488x16298,node13440x16298,by simp⟩

theorem node1922176x2086216 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,2,2,2,2,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-33),([8,3,1,1,1,1,1,1],-83),([8,3,2,2,2],-78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130388,node130176x130388,node87168x130388,by simp⟩

theorem node129552x130388 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (-78 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],-97),([5,5,2,1,1],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16298,node16208x16298,node14864x16298,by simp⟩

theorem node129664x130388 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (-83 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-97),([8,2,2,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16298,node14976x16298,by simp⟩

theorem node106624x130388 : directEndpoint [8,6,2,1] [3,2,2,2,2,1,1,1,1,1,1] = (-33 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2086216 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,2,2,2,2,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-78),([8,2,2,1,1,1,1,1],-83),([8,6,2,1],-33)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130388,node129664x130388,node106624x130388,by simp⟩

theorem node122822784x133517856 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,2,2,2,2,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-28),([8,6,2,1,1,1,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2086216,node2072704x2086216,by simp⟩

theorem pass133517856 : sourceCheck [6,4,3,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133517856]
  decide +kernel

theorem node16200x15018 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x120148 : directEndpoint [4,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15018,node16200x15018,by simp⟩

theorem node130176x120148 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,2,2,2,2,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],-50),([8,3,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x15018,node15488x15018,by simp⟩

theorem node13440x15018 : directEndpoint [8,3,2,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x120148 : directEndpoint [8,3,2,2,2] [3,2,2,2,2,2,2,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],15),([8,3,1,1,1],35),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x15018,node15488x15018,node13440x15018,by simp⟩

theorem node1922176x1922376 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,2,2,2,2,2,2,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-5),([8,3,1,1,1,1,1,1],-15),([8,3,2,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x120148,node130176x120148,node87168x120148,by simp⟩

theorem node129552x120148 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,2,2,2,2,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],35),([5,5,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x15018,node16208x15018,node14864x15018,by simp⟩

theorem node129664x120148 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,2,2,2,2,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],35),([8,2,2,1,1],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x15018,node14976x15018,by simp⟩

theorem node106624x120148 : directEndpoint [8,6,2,1] [3,2,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1922376 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,2,2,2,2,2,2,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],50),([8,2,2,1,1,1,1,1],-15),([8,6,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x120148,node129664x120148,node106624x120148,by simp⟩

theorem node122822784x123032096 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,2,2,2,2,2,2,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],60),([8,6,2,1,1,1,1,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1922376,node2072704x1922376,by simp⟩

theorem pass123032096 : sourceCheck [6,4,3,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032096]
  decide +kernel

theorem node16200x16380 : directEndpoint [4,3,2,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (2080 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x131044 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (1970 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],110),([4,3,2,1,1,1,1,1],2080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16380,node16200x16380,by simp⟩

theorem node130176x131044 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (3190 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x131044 : directEndpoint [8,3,2,2,2] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2096712 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,1,1,1,1,1,1,1,1,1,1,1] = (-2420 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],1970),([8,3,1,1,1,1,1,1],3190),([8,3,2,2,2],-1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131044,node130176x131044,node87168x131044,by simp⟩

theorem node16208x16380 : directEndpoint [5,2,2,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (1650 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x16380 : directEndpoint [5,5,2,1,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (-770 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x131044 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],2080),([5,2,2,1,1,1,1,1],1650),([5,5,2,1,1],-770)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16380,node16208x16380,node14864x16380,by simp⟩

theorem node129664x131044 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (3190 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x131044 : directEndpoint [8,6,2,1] [3,3,1,1,1,1,1,1,1,1,1,1,1] = (1970 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096712 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,1,1,1,1,1,1,1,1,1,1,1] = (2420 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-1200),([8,2,2,1,1,1,1,1],3190),([8,6,2,1],1970)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131044,node129664x131044,node106624x131044,by simp⟩

theorem node122822784x134189600 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,1,1,1,1,1,1,1,1,1,1,1] = (-4840 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-2420),([8,6,2,1,1,1,1,1],2420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096712,node2072704x2096712,by simp⟩

theorem pass134189600 : sourceCheck [6,4,3,3,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134189600]
  decide +kernel

theorem node1864x2042 : directEndpoint [4,3,2,1,1] [2,2,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16340 : directEndpoint [4,3,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],26),([4,1,1,1,1,1,1,1],8),([4,3,2,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2042,node2040x2042,node1864x2042,by simp⟩

theorem node120136x130724 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,2,2,1,1,1,1,1,1,1] = (-74 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],26),([4,3,2,1,1,1,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16340,node16200x16340,by simp⟩

theorem node130176x130724 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1] = (-86 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15488x16340 : directEndpoint [8,3,1,1,1] [3,2,2,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node13440x16340 : directEndpoint [8,3,2,1] [3,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130724 : directEndpoint [8,3,2,2,2] [3,3,2,2,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-42),([8,3,1,1,1],-30),([8,3,2,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16340,node15488x16340,node13440x16340,by simp⟩

theorem node1922176x2091592 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,2,2,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-74),([8,3,1,1,1,1,1,1],-86),([8,3,2,2,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130724,node130176x130724,node87168x130724,by simp⟩

theorem node16208x16340 : directEndpoint [5,2,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x130724 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],-48),([5,2,2,1,1,1,1,1],-30),([5,5,2,1,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16340,node16208x16340,node14864x16340,by simp⟩

theorem node14976x16340 : directEndpoint [8,2,2,1,1] [3,2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130724 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1] = (-86 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-30),([8,2,2,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16340,node14976x16340,by simp⟩

theorem node106624x130724 : directEndpoint [8,6,2,1] [3,3,2,2,1,1,1,1,1,1,1] = (-74 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2091592 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-24),([8,2,2,1,1,1,1,1],-86),([8,6,2,1],-74)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130724,node129664x130724,node106624x130724,by simp⟩

theorem node122822784x133861920 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,2,2,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-12),([8,6,2,1,1,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2091592,node2072704x2091592,by simp⟩

theorem pass133861920 : sourceCheck [6,4,3,3,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133861920]
  decide +kernel

theorem node1864x1962 : directEndpoint [4,3,2,1,1] [2,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x15700 : directEndpoint [4,3,2,1,1,1,1,1] [3,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],6),([4,1,1,1,1,1,1,1],-8),([4,3,2,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1962,node2040x1962,node1864x1962,by simp⟩

theorem node120136x125604 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,2,2,2,2,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],6),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15700,node16200x15700,by simp⟩

theorem node130176x125604 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,2,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15488x15700 : directEndpoint [8,3,1,1,1] [3,2,2,2,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node13440x15700 : directEndpoint [8,3,2,1] [3,2,2,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x125604 : directEndpoint [8,3,2,2,2] [3,3,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-2),([8,3,1,1,1],2),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x15700,node15488x15700,node13440x15700,by simp⟩

theorem node1922176x2009672 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,2,2,2,2,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-6),([8,3,1,1,1,1,1,1],-2),([8,3,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x125604,node130176x125604,node87168x125604,by simp⟩

theorem node16208x15700 : directEndpoint [5,2,2,1,1,1,1,1] [3,2,2,2,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x125604 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],2),([5,5,2,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x15700,node16208x15700,node14864x15700,by simp⟩

theorem node14976x15700 : directEndpoint [8,2,2,1,1] [3,2,2,2,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x125604 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,2,2,2,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],2),([8,2,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x15700,node14976x15700,by simp⟩

theorem node106624x125604 : directEndpoint [8,6,2,1] [3,3,2,2,2,2,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2009672 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,2,2,2,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],0),([8,2,2,1,1,1,1,1],-2),([8,6,2,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x125604,node129664x125604,node106624x125604,by simp⟩

theorem node122822784x128619040 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,2,2,2,2,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-4),([8,6,2,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2009672,node2072704x2009672,by simp⟩

theorem pass128619040 : sourceCheck [6,4,3,3,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128619040]
  decide +kernel

theorem node2040x2044 : directEndpoint [4,1,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x2044 : directEndpoint [4,3,2,1,1] [3,1,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16356 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],29),([4,1,1,1,1,1,1,1],36),([4,3,2,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2044,node2040x2044,node1864x2044,by simp⟩

theorem node120136x130852 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,1,1,1,1,1,1,1,1] = (-157 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],29),([4,3,2,1,1,1,1,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16356,node16200x16356,by simp⟩

theorem node130176x130852 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1] = (85 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130852 : directEndpoint [8,3,2,2,2] [3,3,3,1,1,1,1,1,1,1,1] = (276 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2093640 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,3,1,1,1,1,1,1,1,1] = (34 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-157),([8,3,1,1,1,1,1,1],85),([8,3,2,2,2],276)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130852,node130176x130852,node87168x130852,by simp⟩

theorem node16208x16356 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1] = (57 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x130852 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1] = (276 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],-128),([5,2,2,1,1,1,1,1],57),([5,5,2,1,1],91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16356,node16208x16356,node14864x16356,by simp⟩

theorem node14976x16356 : directEndpoint [8,2,2,1,1] [3,3,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130852 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1] = (85 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],57),([8,2,2,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16356,node14976x16356,by simp⟩

theorem node106624x130852 : directEndpoint [8,6,2,1] [3,3,3,1,1,1,1,1,1,1,1] = (-157 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2093640 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,3,1,1,1,1,1,1,1,1] = (-34 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],276),([8,2,2,1,1,1,1,1],85),([8,6,2,1],-157)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130852,node129664x130852,node106624x130852,by simp⟩

theorem node122822784x133992992 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,3,1,1,1,1,1,1,1,1] = (68 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],34),([8,6,2,1,1,1,1,1],-34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2093640,node2072704x2093640,by simp⟩

theorem pass133992992 : sourceCheck [6,4,3,3,3,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133992992]
  decide +kernel

theorem node2040x2004 : directEndpoint [4,1,1,1,1,1,1,1] [3,2,2,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x2004 : directEndpoint [4,3,2,1,1] [3,2,2,1,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16036 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],5),([4,1,1,1,1,1,1,1],-4),([4,3,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2004,node2040x2004,node1864x2004,by simp⟩

theorem node120136x128292 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,2,2,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16036,node16200x16036,by simp⟩

theorem node130176x128292 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,2,2,1,1,1,1] = (13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x128292 : directEndpoint [8,3,2,2,2] [3,3,3,2,2,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2052680 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,3,2,2,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-5),([8,3,1,1,1,1,1,1],13),([8,3,2,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x128292,node130176x128292,node87168x128292,by simp⟩

theorem node16208x16036 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,2,2,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x128292 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,2,2,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],9),([5,5,2,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16036,node16208x16036,node14864x16036,by simp⟩

theorem node14976x16036 : directEndpoint [8,2,2,1,1] [3,3,2,2,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x128292 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,2,2,1,1,1,1] = (13 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],9),([8,2,2,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16036,node14976x16036,by simp⟩

theorem node106624x128292 : directEndpoint [8,6,2,1] [3,3,3,2,2,1,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2052680 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,3,2,2,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],12),([8,2,2,1,1,1,1,1],13),([8,6,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x128292,node129664x128292,node106624x128292,by simp⟩

theorem node122822784x131371552 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,3,2,2,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6),([8,6,2,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2052680,node2072704x2052680,by simp⟩

theorem pass131371552 : sourceCheck [6,4,3,3,3,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131371552]
  decide +kernel

theorem node2040x1364 : directEndpoint [4,1,1,1,1,1,1,1] [3,2,2,2,2] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x1364 : directEndpoint [4,3,2,1,1] [3,2,2,2,2] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x10916 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-3),([4,1,1,1,1,1,1,1],4),([4,3,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1364,node2040x1364,node1864x1364,by simp⟩

theorem node120136x87332 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,2,2,2,2] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10916,node16200x10916,by simp⟩

theorem node130176x87332 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,2,2,2,2] = (-11 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x87332 : directEndpoint [8,3,2,2,2] [3,3,3,2,2,2,2] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1397320 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,3,2,2,2,2] = (2 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],3),([8,3,1,1,1,1,1,1],-11),([8,3,2,2,2],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x87332,node130176x87332,node87168x87332,by simp⟩

theorem node16208x10916 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,2,2,2,2] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x87332 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,2,2,2,2] = (-12 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],-7),([5,5,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x10916,node16208x10916,node14864x10916,by simp⟩

theorem node14976x10916 : directEndpoint [8,2,2,1,1] [3,3,2,2,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x87332 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,2,2,2,2] = (-11 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-7),([8,2,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x10916,node14976x10916,by simp⟩

theorem node106624x87332 : directEndpoint [8,6,2,1] [3,3,3,2,2,2,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1397320 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,3,2,2,2,2] = (-2 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-12),([8,2,2,1,1,1,1,1],-11),([8,6,2,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x87332,node129664x87332,node106624x87332,by simp⟩

theorem node122822784x89428512 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,3,2,2,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1397320,node2072704x1397320,by simp⟩

theorem pass89428512 : sourceCheck [6,4,3,3,3,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89428512]
  decide +kernel

theorem node2040x2020 : directEndpoint [4,1,1,1,1,1,1,1] [3,3,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x2020 : directEndpoint [4,3,2,1,1] [3,3,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16164 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,3,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],2),([4,1,1,1,1,1,1,1],6),([4,3,2,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2020,node2040x2020,node1864x2020,by simp⟩

theorem node120136x129316 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,3,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([4,3,2,1,1,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16164,node16200x16164,by simp⟩

theorem node130176x129316 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,3,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x129316 : directEndpoint [8,3,2,2,2] [3,3,3,3,1,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2069064 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,3,3,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-16),([8,3,1,1,1,1,1,1],4),([8,3,2,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129316,node130176x129316,node87168x129316,by simp⟩

theorem node16208x16164 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,3,1,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x129316 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,3,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],-14),([5,2,2,1,1,1,1,1],3),([5,5,2,1,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16164,node16208x16164,node14864x16164,by simp⟩

theorem node14976x16164 : directEndpoint [8,2,2,1,1] [3,3,3,1,1,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x129316 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,3,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],3),([8,2,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16164,node14976x16164,by simp⟩

theorem node106624x129316 : directEndpoint [8,6,2,1] [3,3,3,3,1,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2069064 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,3,3,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],24),([8,2,2,1,1,1,1,1],4),([8,6,2,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x129316,node129664x129316,node106624x129316,by simp⟩

theorem node122822784x132420128 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,3,3,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],4),([8,6,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2069064,node2072704x2069064,by simp⟩

theorem pass132420128 : sourceCheck [6,4,3,3,3,3,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132420128]
  decide +kernel

theorem node2040x1828 : directEndpoint [4,1,1,1,1,1,1,1] [3,3,3,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x1828 : directEndpoint [4,3,2,1,1] [3,3,3,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x14628 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,3,3,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],2),([4,1,1,1,1,1,1,1],3),([4,3,2,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1828,node2040x1828,node1864x1828,by simp⟩

theorem node120136x117028 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,3,3,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([4,3,2,1,1,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14628,node16200x14628,by simp⟩

theorem node130176x117028 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,3,3,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x117028 : directEndpoint [8,3,2,2,2] [3,3,3,3,3,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1872456 : directEndpoint [8,3,2,2,2,2,1,1] [4,3,3,3,3,3,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-10),([8,3,1,1,1,1,1,1],4),([8,3,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x117028,node130176x117028,node87168x117028,by simp⟩

theorem node16208x14628 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,3,3,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x117028 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,3,3,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],-8),([5,2,2,1,1,1,1,1],3),([5,5,2,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x14628,node16208x14628,node14864x14628,by simp⟩

theorem node14976x14628 : directEndpoint [8,2,2,1,1] [3,3,3,3,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x117028 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,3,3,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],3),([8,2,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x14628,node14976x14628,by simp⟩

theorem node106624x117028 : directEndpoint [8,6,2,1] [3,3,3,3,3,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1872456 : directEndpoint [8,6,2,1,1,1,1,1] [4,3,3,3,3,3,1,1] = (-1 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],15),([8,2,2,1,1,1,1,1],4),([8,6,2,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x117028,node129664x117028,node106624x117028,by simp⟩

theorem node122822784x119837216 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,3,3,3,3,3,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],1),([8,6,2,1,1,1,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1872456,node2072704x1872456,by simp⟩

theorem pass119837216 : sourceCheck [6,4,3,3,3,3,3,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x119837216]
  decide +kernel

theorem node120136x131048 : directEndpoint [4,3,2,2,2,2,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x131048 : directEndpoint [8,3,1,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1] = (-2222 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x131048 : directEndpoint [8,3,2,2,2] [4,2,1,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2096776 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,2,1,1,1,1,1,1,1,1,1,1,1] = (2464 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-10),([8,3,1,1,1,1,1,1],-2222),([8,3,2,2,2],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131048,node130176x131048,node87168x131048,by simp⟩

theorem node129552x131048 : directEndpoint [5,5,2,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x131048 : directEndpoint [8,2,2,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1] = (-2222 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x131048 : directEndpoint [8,6,2,1] [4,2,1,1,1,1,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096776 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,2,1,1,1,1,1,1,1,1,1,1,1] = (-2464 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],252),([8,2,2,1,1,1,1,1],-2222),([8,6,2,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131048,node129664x131048,node106624x131048,by simp⟩

theorem node122822784x134193696 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,2,1,1,1,1,1,1,1,1,1,1,1] = (4928 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2464),([8,6,2,1,1,1,1,1],-2464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096776,node2072704x2096776,by simp⟩

theorem pass134193696 : sourceCheck [6,4,4,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134193696]
  decide +kernel

theorem node5448x8170 : directEndpoint [4,3,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x130728 : directEndpoint [4,3,2,2,2,2,1,1] [4,2,2,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],28),([4,3,2,2,2],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8170,node5448x8170,by simp⟩

theorem node130176x130728 : directEndpoint [8,3,1,1,1,1,1,1] [4,2,2,2,1,1,1,1,1,1,1] = (46 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],28),([8,3,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8170,node7296x8170,by simp⟩

theorem node87168x130728 : directEndpoint [8,3,2,2,2] [4,2,2,2,1,1,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2091656 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,2,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-6),([8,3,1,1,1,1,1,1],46),([8,3,2,2,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130728,node130176x130728,node87168x130728,by simp⟩

theorem node129552x130728 : directEndpoint [5,5,2,1,1,1,1,1] [4,2,2,2,1,1,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],18),([5,5,2,1],-22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8170,node6672x8170,by simp⟩

theorem node129664x130728 : directEndpoint [8,2,2,1,1,1,1,1] [4,2,2,2,1,1,1,1,1,1,1] = (46 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],18),([8,2,2,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8170,node6784x8170,by simp⟩

theorem node106624x130728 : directEndpoint [8,6,2,1] [4,2,2,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2091656 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,2,2,2,1,1,1,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],4),([8,2,2,1,1,1,1,1],46),([8,6,2,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130728,node129664x130728,node106624x130728,by simp⟩

theorem node122822784x133866016 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,2,2,2,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-48),([8,6,2,1,1,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2091656,node2072704x2091656,by simp⟩

theorem pass133866016 : sourceCheck [6,4,4,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133866016]
  decide +kernel

theorem node120136x130888 : directEndpoint [4,3,2,2,2,2,1,1] [4,3,2,1,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x130888 : directEndpoint [8,3,1,1,1,1,1,1] [4,3,2,1,1,1,1,1,1,1,1] = (-77 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130888 : directEndpoint [8,3,2,2,2] [4,3,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2094216 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,3,2,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-7),([8,3,1,1,1,1,1,1],-77),([8,3,2,2,2],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130888,node130176x130888,node87168x130888,by simp⟩

theorem node129552x130888 : directEndpoint [5,5,2,1,1,1,1,1] [4,3,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130888 : directEndpoint [8,2,2,1,1,1,1,1] [4,3,2,1,1,1,1,1,1,1,1] = (-77 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x130888 : directEndpoint [8,6,2,1] [4,3,2,1,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2094216 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,3,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],42),([8,2,2,1,1,1,1,1],-77),([8,6,2,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130888,node129664x130888,node106624x130888,by simp⟩

theorem node122822784x134029856 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,3,2,1,1,1,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],112),([8,6,2,1,1,1,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2094216,node2072704x2094216,by simp⟩

theorem pass134029856 : sourceCheck [6,4,4,3,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134029856]
  decide +kernel

theorem node120136x128328 : directEndpoint [4,3,2,2,2,2,1,1] [4,3,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x128328 : directEndpoint [8,3,1,1,1,1,1,1] [4,3,2,2,2,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x128328 : directEndpoint [8,3,2,2,2] [4,3,2,2,2,1,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2053256 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,3,2,2,2,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-3),([8,3,1,1,1,1,1,1],7),([8,3,2,2,2],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x128328,node130176x128328,node87168x128328,by simp⟩

theorem node129552x128328 : directEndpoint [5,5,2,1,1,1,1,1] [4,3,2,2,2,1,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x128328 : directEndpoint [8,2,2,1,1,1,1,1] [4,3,2,2,2,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x128328 : directEndpoint [8,6,2,1] [4,3,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2053256 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,3,2,2,2,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-14),([8,2,2,1,1,1,1,1],7),([8,6,2,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x128328,node129664x128328,node106624x128328,by simp⟩

theorem node122822784x131408416 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,3,2,2,2,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-24),([8,6,2,1,1,1,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2053256,node2072704x2053256,by simp⟩

theorem pass131408416 : sourceCheck [6,4,4,3,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131408416]
  decide +kernel

theorem node120136x129608 : directEndpoint [4,3,2,2,2,2,1,1] [4,3,3,2,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x129608 : directEndpoint [8,3,1,1,1,1,1,1] [4,3,3,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x129608 : directEndpoint [8,3,2,2,2] [4,3,3,2,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2073736 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,3,3,2,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-4),([8,3,1,1,1,1,1,1],16),([8,3,2,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129608,node130176x129608,node87168x129608,by simp⟩

theorem node129552x129608 : directEndpoint [5,5,2,1,1,1,1,1] [4,3,3,2,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x129608 : directEndpoint [8,2,2,1,1,1,1,1] [4,3,3,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x129608 : directEndpoint [8,6,2,1] [4,3,3,2,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2073736 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,3,3,2,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],12),([8,2,2,1,1,1,1,1],16),([8,6,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x129608,node129664x129608,node106624x129608,by simp⟩

theorem node122822784x132719136 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,3,3,2,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-8),([8,6,2,1,1,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2073736,node2072704x2073736,by simp⟩

theorem pass132719136 : sourceCheck [6,4,4,3,3,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132719136]
  decide +kernel

theorem node120136x119368 : directEndpoint [4,3,2,2,2,2,1,1] [4,3,3,3,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x119368 : directEndpoint [8,3,1,1,1,1,1,1] [4,3,3,3,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x119368 : directEndpoint [8,3,2,2,2] [4,3,3,3,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1909896 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,3,3,3,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-1),([8,3,1,1,1,1,1,1],1),([8,3,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x119368,node130176x119368,node87168x119368,by simp⟩

theorem node129552x119368 : directEndpoint [5,5,2,1,1,1,1,1] [4,3,3,3,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x119368 : directEndpoint [8,2,2,1,1,1,1,1] [4,3,3,3,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x119368 : directEndpoint [8,6,2,1] [4,3,3,3,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1909896 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,3,3,3,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],0),([8,2,2,1,1,1,1,1],1),([8,6,2,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x119368,node129664x119368,node106624x119368,by simp⟩

theorem node122822784x122233376 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,3,3,3,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-2),([8,6,2,1,1,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1909896,node2072704x1909896,by simp⟩

theorem pass122233376 : sourceCheck [6,4,4,3,3,3,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122233376]
  decide +kernel

theorem node120136x130952 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,1,1,1,1,1,1,1,1,1] = (440 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x130952 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,1,1,1,1,1,1,1,1,1] = (-440 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130952 : directEndpoint [8,3,2,2,2] [4,4,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2095240 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,1,1,1,1,1,1,1,1,1] = (1312 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],440),([8,3,1,1,1,1,1,1],-440),([8,3,2,2,2],432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130952,node130176x130952,node87168x130952,by simp⟩

theorem node129552x130952 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130952 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,1,1,1,1,1,1,1,1,1] = (-440 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x130952 : directEndpoint [8,6,2,1] [4,4,1,1,1,1,1,1,1,1,1] = (440 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2095240 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,1,1,1,1,1,1,1,1,1] = (-1312 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],432),([8,2,2,1,1,1,1,1],-440),([8,6,2,1],440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130952,node129664x130952,node106624x130952,by simp⟩

theorem node122822784x134095392 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,1,1,1,1,1,1,1,1,1] = (2624 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],1312),([8,6,2,1,1,1,1,1],-1312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095240,node2072704x2095240,by simp⟩

theorem pass134095392 : sourceCheck [6,4,4,4,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134095392]
  decide +kernel

theorem node120136x129672 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x129672 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,2,2,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x129672 : directEndpoint [8,3,2,2,2] [4,4,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2074760 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-4),([8,3,1,1,1,1,1,1],4),([8,3,2,2,2],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129672,node130176x129672,node87168x129672,by simp⟩

theorem node129552x129672 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x129672 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,2,2,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x129672 : directEndpoint [8,6,2,1] [4,4,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2074760 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,2,2,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-8),([8,2,2,1,1,1,1,1],4),([8,6,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x129672,node129664x129672,node106624x129672,by simp⟩

theorem node122822784x132784672 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,2,2,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-16),([8,6,2,1,1,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2074760,node2072704x2074760,by simp⟩

theorem pass132784672 : sourceCheck [6,4,4,4,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132784672]
  decide +kernel

theorem node120136x130184 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,3,1,1,1,1,1,1] = (-13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x130184 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,3,1,1,1,1,1,1] = (13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130184 : directEndpoint [8,3,2,2,2] [4,4,3,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2082952 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,3,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-13),([8,3,1,1,1,1,1,1],13),([8,3,2,2,2],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130184,node130176x130184,node87168x130184,by simp⟩

theorem node129552x130184 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,3,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130184 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,3,1,1,1,1,1,1] = (13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x130184 : directEndpoint [8,6,2,1] [4,4,3,1,1,1,1,1,1] = (-13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2082952 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,3,1,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-18),([8,2,2,1,1,1,1,1],13),([8,6,2,1],-13)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130184,node129664x130184,node106624x130184,by simp⟩

theorem node122822784x133308960 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,3,1,1,1,1,1,1] = (-88 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-44),([8,6,2,1,1,1,1,1],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2082952,node2072704x2082952,by simp⟩

theorem pass133308960 : sourceCheck [6,4,4,4,3,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133308960]
  decide +kernel

theorem node120136x119944 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,3,2,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x119944 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,3,2,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x119944 : directEndpoint [8,3,2,2,2] [4,4,3,2,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1919112 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,3,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-1),([8,3,1,1,1,1,1,1],1),([8,3,2,2,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x119944,node130176x119944,node87168x119944,by simp⟩

theorem node129552x119944 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,3,2,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x119944 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,3,2,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x119944 : directEndpoint [8,6,2,1] [4,4,3,2,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1919112 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,3,2,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-2),([8,2,2,1,1,1,1,1],1),([8,6,2,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x119944,node129664x119944,node106624x119944,by simp⟩

theorem node122822784x122823200 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,3,2,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-4),([8,6,2,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1919112,node2072704x1919112,by simp⟩

theorem pass122823200 : sourceCheck [6,4,4,4,3,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122823200]
  decide +kernel

theorem node120136x124040 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,3,3,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x124040 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,3,3,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x124040 : directEndpoint [8,3,2,2,2] [4,4,3,3,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1984648 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,3,3,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],2),([8,3,1,1,1,1,1,1],-2),([8,3,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x124040,node130176x124040,node87168x124040,by simp⟩

theorem node129552x124040 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,3,3,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x124040 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,3,3,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x124040 : directEndpoint [8,6,2,1] [4,4,3,3,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1984648 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,3,3,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],0),([8,2,2,1,1,1,1,1],-2),([8,6,2,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x124040,node129664x124040,node106624x124040,by simp⟩

theorem node122822784x127017504 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,3,3,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],4),([8,6,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1984648,node2072704x1984648,by simp⟩

theorem pass127017504 : sourceCheck [6,4,4,4,3,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x127017504]
  decide +kernel


def rows69 : List (List ℕ) := [[5,5,5,4,3,2,2,1],[5,5,5,4,3,3,1,1],[5,5,5,4,3,3,2],[5,5,5,4,4,1,1,1,1],[5,5,5,4,4,2,1,1],[5,5,5,4,4,2,2],[5,5,5,4,4,3,1],[5,5,5,4,4,4],[5,5,5,5,1,1,1,1,1,1,1],[5,5,5,5,2,1,1,1,1,1],[5,5,5,5,2,2,1,1,1],[5,5,5,5,2,2,2,1],[5,5,5,5,3,1,1,1,1],[5,5,5,5,3,2,1,1],[5,5,5,5,3,2,2],[5,5,5,5,3,3,1]]
theorem src69 : rows69.all sourceCheck = true := by decide +kernel
theorem norm69 : (rows69.map (sourceTerm 27 X)).sum = (8872412144785323982848000 : ℤ) := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 27 X true)).sum = (325859500590297353551872000 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 27 X false)).sum = (932409858124712229470208000 : ℤ) := by decide +kernel

def rows70 : List (List ℕ) := [[5,5,5,5,4,1,1,1],[5,5,5,5,4,2,1],[5,5,5,5,4,3],[5,5,5,5,5,1,1],[5,5,5,5,5,2],[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,2,1,1,1,1,1],[6,2,2,2,2,2,2,2,2,2,1,1,1],[6,2,2,2,2,2,2,2,2,2,2,1]]
theorem src70 : rows70.all sourceCheck = true := by
  simp only [rows70,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134217632,by decide +kernel,pass134216352,by decide +kernel,pass134195872,by decide +kernel,by decide +kernel,by decide +kernel,pass128625312,by decide +kernel⟩
theorem norm70 : (rows70.map (sourceTerm 27 X)).sum = (109075996240979534807040000 : ℤ) := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 27 X true)).sum = (260829828325306115678421049443876864000 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 27 X false)).sum = (260965252754103385026769529164529664000 : ℤ) := by decide +kernel

def rows71 : List (List ℕ) := [[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src71 : rows71.all sourceCheck = true := by
  simp only [rows71,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134216992,by decide +kernel,pass134206752,by decide +kernel⟩
theorem norm71 : (rows71.map (sourceTerm 27 X)).sum = (20940397151039638272000000 : ℤ) := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 27 X true)).sum = (30096486352196192522846170426540032000 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 27 X false)).sum = (30097473523393547770223686413484032000 : ℤ) := by decide +kernel

def rows72 : List (List ℕ) := [[6,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,2,1,1,1,1,1,1],[6,3,2,2,2,2,2,2,2,1,1,1,1],[6,3,2,2,2,2,2,2,2,2,1,1],[6,3,2,2,2,2,2,2,2,2,2],[6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,2,1,1,1,1,1,1,1],[6,3,3,2,2,2,2,2,1,1,1,1,1],[6,3,3,2,2,2,2,2,2,1,1,1],[6,3,3,2,2,2,2,2,2,2,1],[6,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,2,1,1,1,1,1,1,1,1]]
theorem src72 : rows72.all sourceCheck = true := by
  simp only [rows72,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134042912,by decide +kernel,by decide +kernel,by decide +kernel,pass89478432,by decide +kernel,pass134211872,by decide +kernel,pass134129952,by decide +kernel,pass132819232,by decide +kernel,by decide +kernel,by decide +kernel,pass134170912,by decide +kernel⟩
theorem norm72 : (rows72.map (sourceTerm 27 X)).sum = (54169599757837877913600000 : ℤ) := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 27 X true)).sum = (23920527485039509600207116337152000 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 27 X false)).sum = (25536228580382576880729849495552000 : ℤ) := by decide +kernel

def rows73 : List (List ℕ) := [[6,3,3,3,2,2,2,1,1,1,1,1,1],[6,3,3,3,2,2,2,2,1,1,1,1],[6,3,3,3,2,2,2,2,2,1,1],[6,3,3,3,2,2,2,2,2,2],[6,3,3,3,3,1,1,1,1,1,1,1,1,1],[6,3,3,3,3,2,1,1,1,1,1,1,1],[6,3,3,3,3,2,2,1,1,1,1,1],[6,3,3,3,3,2,2,2,1,1,1],[6,3,3,3,3,2,2,2,2,1],[6,3,3,3,3,3,1,1,1,1,1,1],[6,3,3,3,3,3,2,1,1,1,1],[6,3,3,3,3,3,2,2,1,1],[6,3,3,3,3,3,2,2,2],[6,3,3,3,3,3,3,1,1,1],[6,3,3,3,3,3,3,2,1],[6,3,3,3,3,3,3,3]]
theorem src73 : rows73.all sourceCheck = true := by
  simp only [rows73,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass133515552,by decide +kernel,pass123029792,by decide +kernel,by decide +kernel,pass133843232,by decide +kernel,pass128600352,by decide +kernel,by decide +kernel,pass131221792,by decide +kernel,pass89278752,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm73 : (rows73.map (sourceTerm 27 X)).sum = (1328078968381541376000000 : ℤ) := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 27 X true)).sum = (5873382681923959637712076800000 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 27 X false)).sum = (6080836396327230602140876800000 : ℤ) := by decide +kernel

def rows74 : List (List ℕ) := [[6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,2,1,1,1,1,1,1,1],[6,4,2,2,2,2,2,2,1,1,1,1,1],[6,4,2,2,2,2,2,2,2,1,1,1],[6,4,2,2,2,2,2,2,2,2,1],[6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,2,1,1,1,1,1,1,1,1],[6,4,3,2,2,2,2,1,1,1,1,1,1],[6,4,3,2,2,2,2,2,1,1,1,1],[6,4,3,2,2,2,2,2,2,1,1]]
theorem src74 : rows74.all sourceCheck = true := by
  simp only [rows74,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass134212128,by decide +kernel,pass134130208,by decide +kernel,pass132819488,by decide +kernel,by decide +kernel,pass134214176,by decide +kernel,pass134173216,by decide +kernel,pass133517856,by decide +kernel,pass123032096⟩
theorem norm74 : (rows74.map (sourceTerm 27 X)).sum = (98921811925873392648192000 : ℤ) := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 27 X true)).sum = (28923680490703250659581676328386560000 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 27 X false)).sum = (28922634759591567399567867732099072000 : ℤ) := by decide +kernel

def rows75 : List (List ℕ) := [[6,4,3,2,2,2,2,2,2,2],[6,4,3,3,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,3,2,1,1,1,1,1,1,1,1,1],[6,4,3,3,2,2,1,1,1,1,1,1,1],[6,4,3,3,2,2,2,1,1,1,1,1],[6,4,3,3,2,2,2,2,1,1,1],[6,4,3,3,2,2,2,2,2,1],[6,4,3,3,3,1,1,1,1,1,1,1,1],[6,4,3,3,3,2,1,1,1,1,1,1],[6,4,3,3,3,2,2,1,1,1,1],[6,4,3,3,3,2,2,2,1,1],[6,4,3,3,3,2,2,2,2],[6,4,3,3,3,3,1,1,1,1,1],[6,4,3,3,3,3,2,1,1,1],[6,4,3,3,3,3,2,2,1],[6,4,3,3,3,3,3,1,1]]
theorem src75 : rows75.all sourceCheck = true := by
  simp only [rows75,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134189600,by decide +kernel,pass133861920,by decide +kernel,pass128619040,by decide +kernel,pass133992992,by decide +kernel,pass131371552,by decide +kernel,pass89428512,pass132420128,by decide +kernel,by decide +kernel,pass119837216⟩
theorem norm75 : (rows75.map (sourceTerm 27 X)).sum = (18546428304896370278400000 : ℤ) := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 27 X true)).sum = (346618758724830444086248734720000 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 27 X false)).sum = (346728075143003319820023889920000 : ℤ) := by decide +kernel

def rows76 : List (List ℕ) := [[6,4,3,3,3,3,3,2],[6,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,2,1,1,1,1,1,1,1,1,1],[6,4,4,2,2,2,1,1,1,1,1,1,1],[6,4,4,2,2,2,2,1,1,1,1,1],[6,4,4,2,2,2,2,2,1,1,1],[6,4,4,2,2,2,2,2,2,1],[6,4,4,3,1,1,1,1,1,1,1,1,1,1],[6,4,4,3,2,1,1,1,1,1,1,1,1],[6,4,4,3,2,2,1,1,1,1,1,1],[6,4,4,3,2,2,2,1,1,1,1],[6,4,4,3,2,2,2,2,1,1],[6,4,4,3,2,2,2,2,2],[6,4,4,3,3,1,1,1,1,1,1,1],[6,4,4,3,3,2,1,1,1,1,1]]
theorem src76 : rows76.all sourceCheck = true := by
  simp only [rows76,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass134193696,by decide +kernel,pass133866016,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134029856,by decide +kernel,pass131408416,by decide +kernel,by decide +kernel,by decide +kernel,pass132719136⟩
theorem norm76 : (rows76.map (sourceTerm 27 X)).sum = (72344406746937332367360000 : ℤ) := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 27 X true)).sum = (422495000913403111921068441600000 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 27 X false)).sum = (424968455811997422889631907840000 : ℤ) := by decide +kernel

def rows77 : List (List ℕ) := [[6,4,4,3,3,2,2,1,1,1],[6,4,4,3,3,2,2,2,1],[6,4,4,3,3,3,1,1,1,1],[6,4,4,3,3,3,2,1,1],[6,4,4,3,3,3,2,2],[6,4,4,3,3,3,3,1],[6,4,4,4,1,1,1,1,1,1,1,1,1],[6,4,4,4,2,1,1,1,1,1,1,1],[6,4,4,4,2,2,1,1,1,1,1],[6,4,4,4,2,2,2,1,1,1],[6,4,4,4,2,2,2,2,1],[6,4,4,4,3,1,1,1,1,1,1],[6,4,4,4,3,2,1,1,1,1],[6,4,4,4,3,2,2,1,1],[6,4,4,4,3,2,2,2],[6,4,4,4,3,3,1,1,1]]
theorem src77 : rows77.all sourceCheck = true := by
  simp only [rows77,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,pass122233376,by decide +kernel,by decide +kernel,pass134095392,by decide +kernel,pass132784672,by decide +kernel,by decide +kernel,pass133308960,by decide +kernel,pass122823200,by decide +kernel,pass127017504⟩
theorem norm77 : (rows77.map (sourceTerm 27 X)).sum = (122161037828032659456000000 : ℤ) := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 27 X true)).sum = (620920648298105272815951052800000 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 27 X false)).sum = (625710023531221718204456140800000 : ℤ) := by decide +kernel

#print axioms neg77
end
end KiwiLean.S0047.FiniteAtlas27
