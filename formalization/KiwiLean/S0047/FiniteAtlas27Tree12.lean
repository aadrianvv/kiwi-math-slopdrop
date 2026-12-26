import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree11

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node8020x8170 : directEndpoint [3,2,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5460x8170 : directEndpoint [3,2,2,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30036x32682 : directEndpoint [3,2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (111 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],-84),([3,2,2,2,2,2],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8170,node5460x8170,by simp⟩

theorem node8144x8170 : directEndpoint [5,2,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (91 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7504x8170 : directEndpoint [5,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x32682 : directEndpoint [5,2,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-295 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],-84),([5,2,1,1,1,1,1,1],91),([5,2,2,2,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8170,node8144x8170,node7504x8170,by simp⟩

theorem node5456x8170 : directEndpoint [5,2,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21840x32682 : directEndpoint [5,2,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2],-27),([5,2,2,2,1,1],120),([5,2,2,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5460x8170,node7504x8170,node5456x8170,by simp⟩

theorem node120144x130730 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (490 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],111),([5,2,2,2,1,1,1,1],-295),([5,2,2,2,2,2],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32682,node32080x32682,node21840x32682,by simp⟩

theorem node959632x1045844 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (490 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],490)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130730,by simp⟩

theorem node961040x1045844 : directEndpoint [5,5,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],30),([5,2,2,2,2,2,1,1],490),([5,5,2,1,1,1,1,1],-340)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130730,node120144x130730,node129552x130730,by simp⟩

theorem node7676432x8366756 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,2,2,2,2,2,1,1,1,1,1,1,1] = (-610 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],490),([5,5,2,2,2,2,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1045844,node961040x1045844,by simp⟩

theorem node961152x1045844 : directEndpoint [8,2,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],490),([8,2,2,1,1,1,1,1],-250)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130730,node129664x130730,by simp⟩

theorem node7677056x8366756 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,2,2,2,2,2,1,1,1,1,1,1,1] = (730 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],490),([8,2,2,2,2,2,1,1],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1045844,node961152x1045844,by simp⟩

theorem node7696x8170 : directEndpoint [5,5,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7712x8170 : directEndpoint [6,4,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6176x8170 : directEndpoint [6,6,1] [2,2,2,1,1,1,1,1,1,1] = (27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30752x32682 : directEndpoint [6,6,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-63),([6,4,1,1,1],-120),([6,6,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8170,node7712x8170,node6176x8170,by simp⟩

theorem node7808x8170 : directEndpoint [8,2,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6272x8170 : directEndpoint [8,4,1] [2,2,2,1,1,1,1,1,1,1] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30848x32682 : directEndpoint [8,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-295 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1],-120),([8,2,1,1,1],-91),([8,4,1],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7712x8170,node7808x8170,node6272x8170,by simp⟩

theorem node24704x32682 : directEndpoint [8,6,1] [2,2,2,2,1,1,1,1,1,1,1] = (111 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x130730 : directEndpoint [8,6,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-490 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1],-84),([8,4,1,1,1],-295),([8,6,1],111)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30752x32682,node30848x32682,node24704x32682,by simp⟩

theorem node1040512x1045844 : directEndpoint [8,6,1,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],250),([8,6,1,1,1],-490)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x130730,node123008x130730,by simp⟩

theorem node925824x1045844 : directEndpoint [8,6,4,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (-490 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1],-490)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123008x130730,by simp⟩

theorem node8265856x8366756 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,2,2,2,2,2,1,1,1,1,1,1,1] = (-730 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-240),([8,6,4,1,1],-490)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1045844,node925824x1045844,by simp⟩

theorem node696448x1045844 : directEndpoint [8,6,2,2,2] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],340),([8,6,1,1,1],-490),([8,6,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x130730,node123008x130730,node106624x130730,by simp⟩

theorem node5382272x8366756 : directEndpoint [8,6,4,3,2] [3,3,2,2,2,2,2,1,1,1,1,1,1,1] = (610 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],-120),([8,6,4,1,1],-490)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1045844,node925824x1045844,by simp⟩

theorem node122822784x133868104 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-610),([8,3,3,3,2,2,1,1],730),([8,6,4,1,1,1,1,1],-730),([8,6,4,3,2],610)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8366756,node7677056x8366756,node8265856x8366756,node5382272x8366756,by simp⟩

theorem pass133868104 : sourceCheck [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133868104]
  decide +kernel

theorem node8020x7850 : directEndpoint [3,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5460x7850 : directEndpoint [3,2,2,2,2,2] [2,2,2,2,2,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30036x31402 : directEndpoint [3,2,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1] = (-9 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],4),([3,2,2,2,2,2],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x7850,node5460x7850,by simp⟩

theorem node8144x7850 : directEndpoint [5,2,1,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7504x7850 : directEndpoint [5,2,2,2,1,1] [2,2,2,2,2,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32080x31402 : directEndpoint [5,2,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],4),([5,2,1,1,1,1,1,1],-5),([5,2,2,2,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x7850,node8144x7850,node7504x7850,by simp⟩

theorem node5456x7850 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21840x31402 : directEndpoint [5,2,2,2,2,2] [2,2,2,2,2,2,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2],5),([5,2,2,2,1,1],-16),([5,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5460x7850,node7504x7850,node5456x7850,by simp⟩

theorem node120144x125610 : directEndpoint [5,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-9),([5,2,2,2,1,1,1,1],25),([5,2,2,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x31402,node32080x31402,node21840x31402,by simp⟩

theorem node959632x1004884 : directEndpoint [5,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x125610,by simp⟩

theorem node961040x1004884 : directEndpoint [5,5,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-70),([5,2,2,2,2,2,1,1],-70),([5,5,2,1,1,1,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x125610,node120144x125610,node129552x125610,by simp⟩

theorem node7676432x8039076 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,2,2,2,2,2,2,2,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-70),([5,5,2,2,2,2,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1004884,node961040x1004884,by simp⟩

theorem node961152x1004884 : directEndpoint [8,2,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-70),([8,2,2,1,1,1,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x125610,node129664x125610,by simp⟩

theorem node7677056x8039076 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-70),([8,2,2,2,2,2,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1004884,node961152x1004884,by simp⟩

theorem node7696x7850 : directEndpoint [5,5,1,1,1] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7712x7850 : directEndpoint [6,4,1,1,1] [2,2,2,2,2,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6176x7850 : directEndpoint [6,6,1] [2,2,2,2,2,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30752x31402 : directEndpoint [6,6,1,1,1] [2,2,2,2,2,2,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-15),([6,4,1,1,1],16),([6,6,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x7850,node7712x7850,node6176x7850,by simp⟩

theorem node7808x7850 : directEndpoint [8,2,1,1,1] [2,2,2,2,2,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6272x7850 : directEndpoint [8,4,1] [2,2,2,2,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30848x31402 : directEndpoint [8,4,1,1,1] [2,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1],16),([8,2,1,1,1],5),([8,4,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7712x7850,node7808x7850,node6272x7850,by simp⟩

theorem node24704x31402 : directEndpoint [8,6,1] [2,2,2,2,2,2,1,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x125610 : directEndpoint [8,6,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1],36),([8,4,1,1,1],25),([8,6,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30752x31402,node30848x31402,node24704x31402,by simp⟩

theorem node1040512x1004884 : directEndpoint [8,6,1,1,1,1,1,1] [3,2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],-210),([8,6,1,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x125610,node123008x125610,by simp⟩

theorem node925824x1004884 : directEndpoint [8,6,4,1,1] [3,2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123008x125610,by simp⟩

theorem node8265856x8039076 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-140),([8,6,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1004884,node925824x1004884,by simp⟩

theorem node696448x1004884 : directEndpoint [8,6,2,2,2] [3,2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],140),([8,6,1,1,1],70),([8,6,2,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x125610,node123008x125610,node106624x125610,by simp⟩

theorem node5382272x8039076 : directEndpoint [8,6,4,3,2] [3,3,2,2,2,2,2,2,2,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],140),([8,6,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1004884,node925824x1004884,by simp⟩

theorem node122822784x128625224 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,2,2,2,2,2,2,2,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],210),([8,3,3,3,2,2,1,1],70),([8,6,4,1,1,1,1,1],-70),([8,6,4,3,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8039076,node7677056x8039076,node8265856x8039076,node5382272x8039076,by simp⟩

theorem pass128625224 : sourceCheck [4,3,3,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128625224]
  decide +kernel

theorem node4052x4090 : directEndpoint [3,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (111 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3920x4090 : directEndpoint [5,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16362 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (229 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],111),([5,1,1,1,1,1,1,1],-6),([5,2,2,1,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4090,node4080x4090,node3920x4090,by simp⟩

theorem node120144x130900 : directEndpoint [5,2,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-75),([5,2,2,1,1,1,1,1],229)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16362,node16208x16362,by simp⟩

theorem node959632x1047204 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130900,by simp⟩

theorem node16200x16362 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x130900 : directEndpoint [4,3,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-75),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16362,node16200x16362,by simp⟩

theorem node129552x130900 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],229),([5,5,2,1,1],-175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16362,node16208x16362,node14864x16362,by simp⟩

theorem node961040x1047204 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1] = (133 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],75),([5,2,2,2,2,2,1,1],154),([5,5,2,1,1,1,1,1],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130900,node120144x130900,node129552x130900,by simp⟩

theorem node7676432x8377636 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,2,2,2,1,1,1,1,1,1,1,1] = (-287 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],154),([5,5,2,2,2,2,1,1],133)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047204,node961040x1047204,by simp⟩

theorem node129664x130900 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (47 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],229),([8,2,2,1,1],-182)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16362,node14976x16362,by simp⟩

theorem node961152x1047204 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1] = (201 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],154),([8,2,2,1,1,1,1,1],47)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130900,node129664x130900,by simp⟩

theorem node7677056x8377636 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,2,2,2,1,1,1,1,1,1,1,1] = (355 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],154),([8,2,2,2,2,2,1,1],201)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047204,node961152x1047204,by simp⟩

theorem node15488x16362 : directEndpoint [8,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-229 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x130900 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (-47 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],182),([8,3,1,1,1],-229)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x16362,node15488x16362,by simp⟩

theorem node123008x130900 : directEndpoint [8,6,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (-154 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1047204 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1] = (-201 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],-47),([8,6,1,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x130900,node123008x130900,by simp⟩

theorem node925824x1047204 : directEndpoint [8,6,4,1,1] [3,3,2,2,2,1,1,1,1,1,1,1,1] = (-154 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8377636 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,2,2,2,1,1,1,1,1,1,1,1] = (-355 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-201),([8,6,4,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1047204,node925824x1047204,by simp⟩

theorem node13440x16362 : directEndpoint [8,3,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130900 : directEndpoint [8,3,2,2,2] [3,2,2,2,1,1,1,1,1,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],175),([8,3,1,1,1],-229),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16362,node15488x16362,node13440x16362,by simp⟩

theorem node106624x130900 : directEndpoint [8,6,2,1] [3,2,2,2,1,1,1,1,1,1,1,1] = (-75 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1047204 : directEndpoint [8,6,2,2,2] [3,3,2,2,2,1,1,1,1,1,1,1,1] = (-133 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],-54),([8,6,1,1,1],-154),([8,6,2,1],-75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x130900,node123008x130900,node106624x130900,by simp⟩

theorem node5382272x8377636 : directEndpoint [8,6,4,3,2] [3,3,3,2,2,2,1,1,1,1,1,1,1,1] = (287 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],-133),([8,6,4,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1047204,node925824x1047204,by simp⟩

theorem node122822784x134042184 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,2,2,2,1,1,1,1,1,1,1,1] = (-136 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-287),([8,3,3,3,2,2,1,1],355),([8,6,4,1,1,1,1,1],-355),([8,6,4,3,2],287)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8377636,node7677056x8377636,node8265856x8377636,node5382272x8377636,by simp⟩

theorem pass134042184 : sourceCheck [4,3,3,3,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042184]
  decide +kernel

theorem node4052x4010 : directEndpoint [3,2,2,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3920x4010 : directEndpoint [5,2,2,1,1,1] [2,2,2,2,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16042 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],3),([5,1,1,1,1,1,1,1],-6),([5,2,2,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4010,node4080x4010,node3920x4010,by simp⟩

theorem node120144x128340 : directEndpoint [5,2,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-15),([5,2,2,1,1,1,1,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16042,node16208x16042,by simp⟩

theorem node959632x1026724 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x128340,by simp⟩

theorem node16200x16042 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x128340 : directEndpoint [4,3,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-15),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16042,node16200x16042,by simp⟩

theorem node129552x128340 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],25),([5,5,2,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16042,node16208x16042,node14864x16042,by simp⟩

theorem node961040x1026724 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,2,2,2,2,2,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],15),([5,2,2,2,2,2,1,1],10),([5,5,2,1,1,1,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x128340,node120144x128340,node129552x128340,by simp⟩

theorem node7676432x8213796 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,2,2,2,2,2,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],10),([5,5,2,2,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026724,node961040x1026724,by simp⟩

theorem node129664x128340 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],25),([8,2,2,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16042,node14976x16042,by simp⟩

theorem node961152x1026724 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,2,2,2,2,2,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],10),([8,2,2,1,1,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x128340,node129664x128340,by simp⟩

theorem node7677056x8213796 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,2,2,2,2,2,1,1,1,1] = (55 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],10),([8,2,2,2,2,2,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026724,node961152x1026724,by simp⟩

theorem node15488x16042 : directEndpoint [8,3,1,1,1] [2,2,2,2,2,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x128340 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],-10),([8,3,1,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x16042,node15488x16042,by simp⟩

theorem node123008x128340 : directEndpoint [8,6,1,1,1] [3,2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1026724 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,2,2,2,2,2,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],-35),([8,6,1,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x128340,node123008x128340,by simp⟩

theorem node925824x1026724 : directEndpoint [8,6,4,1,1] [3,3,2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8213796 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,2,2,2,2,2,1,1,1,1] = (-55 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-45),([8,6,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1026724,node925824x1026724,by simp⟩

theorem node13440x16042 : directEndpoint [8,3,2,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x128340 : directEndpoint [8,3,2,2,2] [3,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],35),([8,3,1,1,1],-25),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16042,node15488x16042,node13440x16042,by simp⟩

theorem node106624x128340 : directEndpoint [8,6,2,1] [3,2,2,2,2,2,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1026724 : directEndpoint [8,6,2,2,2] [3,3,2,2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],10),([8,6,1,1,1],-10),([8,6,2,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x128340,node123008x128340,node106624x128340,by simp⟩

theorem node5382272x8213796 : directEndpoint [8,6,4,3,2] [3,3,3,2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],15),([8,6,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1026724,node925824x1026724,by simp⟩

theorem node122822784x131420744 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,2,2,2,2,2,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],5),([8,3,3,3,2,2,1,1],55),([8,6,4,1,1,1,1,1],-55),([8,6,4,3,2],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8213796,node7677056x8213796,node8265856x8213796,node5382272x8213796,by simp⟩

theorem pass131420744 : sourceCheck [4,3,3,3,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131420744]
  decide +kernel

theorem node4052x2730 : directEndpoint [3,2,2,1,1,1,1,1] [2,2,2,2,2,2] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3920x2730 : directEndpoint [5,2,2,1,1,1] [2,2,2,2,2,2] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x10922 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,2,2,2,2,2] = (-35 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-9),([5,1,1,1,1,1,1,1],10),([5,2,2,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x2730,node4080x2730,node3920x2730,by simp⟩

theorem node120144x87380 : directEndpoint [5,2,2,2,2,2,1,1] [3,2,2,2,2,2,2,2] = (-70 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-35),([5,2,2,1,1,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10922,node16208x10922,by simp⟩

theorem node959632x699044 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,2,2,2,2,2,2,2] = (-70 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x87380,by simp⟩

theorem node16200x10922 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x87380 : directEndpoint [4,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,2] = (35 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-35),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10922,node16200x10922,by simp⟩

theorem node129552x87380 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,2,2,2,2,2] = (70 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],-35),([5,5,2,1,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x10922,node16208x10922,node14864x10922,by simp⟩

theorem node961040x699044 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,2,2,2,2,2,2,2] = (-35 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],35),([5,2,2,2,2,2,1,1],-70),([5,5,2,1,1,1,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x87380,node120144x87380,node129552x87380,by simp⟩

theorem node7676432x5592356 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,2,2,2,2,2,2,2] = (105 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-70),([5,5,2,2,2,2,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x699044,node961040x699044,by simp⟩

theorem node129664x87380 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,2,2,2,2,2] = (-105 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-35),([8,2,2,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x10922,node14976x10922,by simp⟩

theorem node961152x699044 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,2,2,2,2,2,2,2] = (-175 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-70),([8,2,2,1,1,1,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x87380,node129664x87380,by simp⟩

theorem node7677056x5592356 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,2,2,2,2,2,2,2] = (-245 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-70),([8,2,2,2,2,2,1,1],-175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x699044,node961152x699044,by simp⟩

theorem node15488x10922 : directEndpoint [8,3,1,1,1] [2,2,2,2,2,2,2] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x87380 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,2,2,2,2,2] = (105 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],70),([8,3,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x10922,node15488x10922,by simp⟩

theorem node123008x87380 : directEndpoint [8,6,1,1,1] [3,2,2,2,2,2,2,2] = (70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x699044 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,2,2,2,2,2,2,2] = (175 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],105),([8,6,1,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x87380,node123008x87380,by simp⟩

theorem node925824x699044 : directEndpoint [8,6,4,1,1] [3,3,2,2,2,2,2,2,2] = (70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x5592356 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,2,2,2,2,2,2,2] = (245 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],175),([8,6,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x699044,node925824x699044,by simp⟩

theorem node13440x10922 : directEndpoint [8,3,2,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x87380 : directEndpoint [8,3,2,2,2] [3,2,2,2,2,2,2,2] = (-70 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-105),([8,3,1,1,1],35),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x10922,node15488x10922,node13440x10922,by simp⟩

theorem node106624x87380 : directEndpoint [8,6,2,1] [3,2,2,2,2,2,2,2] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x699044 : directEndpoint [8,6,2,2,2] [3,3,2,2,2,2,2,2,2] = (35 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],-70),([8,6,1,1,1],70),([8,6,2,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x87380,node123008x87380,node106624x87380,by simp⟩

theorem node5382272x5592356 : directEndpoint [8,6,4,3,2] [3,3,3,2,2,2,2,2,2,2] = (-105 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],35),([8,6,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x699044,node925824x699044,by simp⟩

theorem node122822784x89477704 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],105),([8,3,3,3,2,2,1,1],-245),([8,6,4,1,1,1,1,1],245),([8,6,4,3,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x5592356,node7677056x5592356,node8265856x5592356,node5382272x5592356,by simp⟩

theorem pass89477704 : sourceCheck [4,3,3,3,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89477704]
  decide +kernel

#print axioms pass89477704
end
end KiwiLean.S0047.FiniteAtlas27
