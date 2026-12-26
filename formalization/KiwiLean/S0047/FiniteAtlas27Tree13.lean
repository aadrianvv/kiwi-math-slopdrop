import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree12

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x16372 : directEndpoint [2,2,2,2,2,2,1,1] [3,2,1,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16372 : directEndpoint [5,2,2,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x130980 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-56),([5,2,2,1,1,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16372,node16208x16372,by simp⟩

theorem node959632x1047844 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130980,by simp⟩

theorem node1864x2046 : directEndpoint [4,3,2,1,1] [2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16372 : directEndpoint [4,3,2,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-56),([4,1,1,1,1,1,1,1],-48),([4,3,2,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2046,node2040x2046,node1864x2046,by simp⟩

theorem node120136x130980 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-56),([4,3,2,1,1,1,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16372,node16200x16372,by simp⟩

theorem node14864x16372 : directEndpoint [5,5,2,1,1] [3,2,1,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x130980 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],-64),([5,2,2,1,1,1,1,1],-84),([5,5,2,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16372,node16208x16372,node14864x16372,by simp⟩

theorem node961040x1047844 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-8),([5,2,2,2,2,2,1,1],-140),([5,5,2,1,1,1,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130980,node120144x130980,node129552x130980,by simp⟩

theorem node7676432x8382756 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,3,2,1,1,1,1,1,1,1,1,1] = (152 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-140),([5,5,2,2,2,2,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047844,node961040x1047844,by simp⟩

theorem node14976x16372 : directEndpoint [8,2,2,1,1] [3,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130980 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-84),([8,2,2,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16372,node14976x16372,by simp⟩

theorem node961152x1047844 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-140),([8,2,2,1,1,1,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130980,node129664x130980,by simp⟩

theorem node7677056x8382756 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,3,2,1,1,1,1,1,1,1,1,1] = (-392 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-140),([8,2,2,2,2,2,1,1],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047844,node961152x1047844,by simp⟩

theorem node130176x130980 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x130980 : directEndpoint [8,6,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1047844 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],112),([8,6,1,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x130980,node123008x130980,by simp⟩

theorem node925824x1047844 : directEndpoint [8,6,4,1,1] [3,3,3,2,1,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8382756 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,3,2,1,1,1,1,1,1,1,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],252),([8,6,4,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1047844,node925824x1047844,by simp⟩

theorem node10896x16372 : directEndpoint [5,3,2,2,2] [3,2,1,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15488x16372 : directEndpoint [8,3,1,1,1] [3,2,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node13440x16372 : directEndpoint [8,3,2,1] [3,2,1,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130980 : directEndpoint [8,3,2,2,2] [3,3,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-140),([8,3,1,1,1],84),([8,3,2,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16372,node15488x16372,node13440x16372,by simp⟩

theorem node106624x130980 : directEndpoint [8,6,2,1] [3,3,2,1,1,1,1,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1047844 : directEndpoint [8,6,2,2,2] [3,3,3,2,1,1,1,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],-120),([8,6,1,1,1],140),([8,6,2,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x130980,node123008x130980,node106624x130980,by simp⟩

theorem node5382272x8382756 : directEndpoint [8,6,4,3,2] [3,3,3,3,2,1,1,1,1,1,1,1,1,1] = (-152 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],12),([8,6,4,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1047844,node925824x1047844,by simp⟩

theorem node122822784x134124104 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,3,2,1,1,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],152),([8,3,3,3,2,2,1,1],-392),([8,6,4,1,1,1,1,1],392),([8,6,4,3,2],-152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8382756,node7677056x8382756,node8265856x8382756,node5382272x8382756,by simp⟩

theorem pass134124104 : sourceCheck [4,3,3,3,3,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134124104]
  decide +kernel

theorem node15018x16212 : directEndpoint [2,2,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16212 : directEndpoint [5,2,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x129700 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-12),([5,2,2,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16212,node16208x16212,by simp⟩

theorem node959632x1037604 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x129700,by simp⟩

theorem node1864x2026 : directEndpoint [4,3,2,1,1] [2,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16212 : directEndpoint [4,3,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-12),([4,1,1,1,1,1,1,1],8),([4,3,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2026,node2040x2026,node1864x2026,by simp⟩

theorem node120136x129700 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-12),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16212,node16200x16212,by simp⟩

theorem node14864x16212 : directEndpoint [5,5,2,1,1] [3,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x129700 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],4),([5,5,2,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16212,node16208x16212,node14864x16212,by simp⟩

theorem node961040x1037604 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,3,2,2,2,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],12),([5,2,2,2,2,2,1,1],-8),([5,5,2,1,1,1,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129700,node120144x129700,node129552x129700,by simp⟩

theorem node7676432x8300836 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,3,2,2,2,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([5,5,2,2,2,2,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037604,node961040x1037604,by simp⟩

theorem node14976x16212 : directEndpoint [8,2,2,1,1] [3,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x129700 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],4),([8,2,2,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16212,node14976x16212,by simp⟩

theorem node961152x1037604 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,3,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-8),([8,2,2,1,1,1,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x129700,node129664x129700,by simp⟩

theorem node7677056x8300836 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,3,2,2,2,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([8,2,2,2,2,2,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037604,node961152x1037604,by simp⟩

theorem node130176x129700 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x129700 : directEndpoint [8,6,1,1,1] [3,3,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1037604 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,3,2,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],-20),([8,6,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x129700,node123008x129700,by simp⟩

theorem node925824x1037604 : directEndpoint [8,6,4,1,1] [3,3,3,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8300836 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,3,2,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],-12),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1037604,node925824x1037604,by simp⟩

theorem node10896x16212 : directEndpoint [5,3,2,2,2] [3,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15488x16212 : directEndpoint [8,3,1,1,1] [3,2,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node13440x16212 : directEndpoint [8,3,2,1] [3,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x129700 : directEndpoint [8,3,2,2,2] [3,3,2,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-20),([8,3,1,1,1],-4),([8,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16212,node15488x16212,node13440x16212,by simp⟩

theorem node106624x129700 : directEndpoint [8,6,2,1] [3,3,2,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1037604 : directEndpoint [8,6,2,2,2] [3,3,3,2,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],-24),([8,6,1,1,1],8),([8,6,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x129700,node123008x129700,node106624x129700,by simp⟩

theorem node5382272x8300836 : directEndpoint [8,6,4,3,2] [3,3,3,3,2,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],-4),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1037604,node925824x1037604,by simp⟩

theorem node122822784x132813384 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,3,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],4),([8,3,3,3,2,2,1,1],4),([8,6,4,1,1,1,1,1],-4),([8,6,4,3,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8300836,node7677056x8300836,node8265856x8300836,node5382272x8300836,by simp⟩

theorem pass132813384 : sourceCheck [4,3,3,3,3,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132813384]
  decide +kernel

theorem node15018x16292 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,2,1,1,1,1,1,1] = (-11 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16292 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x130340 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-11),([5,2,2,1,1,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16292,node16208x16292,by simp⟩

theorem node959632x1042724 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,2,1,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130340,by simp⟩

theorem node2026x2036 : directEndpoint [2,2,2,1,1,1,1,1] [3,2,1,1,1,1,1,1] = (-11 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x2036 : directEndpoint [4,1,1,1,1,1,1,1] [3,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x2036 : directEndpoint [4,3,2,1,1] [3,2,1,1,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x16292 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1] = (32 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-11),([4,1,1,1,1,1,1,1],-6),([4,3,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2036,node2040x2036,node1864x2036,by simp⟩

theorem node120136x130340 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1,1] = (43 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-11),([4,3,2,1,1,1,1,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16292,node16200x16292,by simp⟩

theorem node14864x16292 : directEndpoint [5,5,2,1,1] [3,3,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x130340 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1] = (-78 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],32),([5,2,2,1,1,1,1,1],-21),([5,5,2,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16292,node16208x16292,node14864x16292,by simp⟩

theorem node961040x1042724 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,3,3,2,1,1,1,1,1,1] = (-153 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],43),([5,2,2,2,2,2,1,1],-32),([5,5,2,1,1,1,1,1],-78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130340,node120144x130340,node129552x130340,by simp⟩

theorem node7676432x8341796 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,3,3,2,1,1,1,1,1,1] = (185 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-32),([5,5,2,2,2,2,1,1],-153)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1042724,node961040x1042724,by simp⟩

theorem node14976x16292 : directEndpoint [8,2,2,1,1] [3,3,2,1,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x130340 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1] = (-31 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-21),([8,2,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16292,node14976x16292,by simp⟩

theorem node961152x1042724 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,3,3,2,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-32),([8,2,2,1,1,1,1,1],-31)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130340,node129664x130340,by simp⟩

theorem node7677056x8341796 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,3,3,2,1,1,1,1,1,1] = (-95 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-32),([8,2,2,2,2,2,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1042724,node961152x1042724,by simp⟩

theorem node130176x130340 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1] = (31 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x130340 : directEndpoint [8,6,1,1,1] [3,3,3,2,1,1,1,1,1,1] = (32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1042724 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,3,3,2,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],31),([8,6,1,1,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x130340,node123008x130340,by simp⟩

theorem node925824x1042724 : directEndpoint [8,6,4,1,1] [3,3,3,3,2,1,1,1,1,1,1] = (32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8341796 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,3,3,2,1,1,1,1,1,1] = (95 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],63),([8,6,4,1,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1042724,node925824x1042724,by simp⟩

theorem node87168x130340 : directEndpoint [8,3,2,2,2] [3,3,3,2,1,1,1,1,1,1] = (78 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x130340 : directEndpoint [8,6,2,1] [3,3,3,2,1,1,1,1,1,1] = (-43 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1042724 : directEndpoint [8,6,2,2,2] [3,3,3,3,2,1,1,1,1,1,1] = (153 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],78),([8,6,1,1,1],32),([8,6,2,1],-43)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x130340,node123008x130340,node106624x130340,by simp⟩

theorem node5382272x8341796 : directEndpoint [8,6,4,3,2] [3,3,3,3,3,2,1,1,1,1,1,1] = (-185 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],153),([8,6,4,1,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1042724,node925824x1042724,by simp⟩

theorem node122822784x133468744 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,3,3,2,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],185),([8,3,3,3,2,2,1,1],-95),([8,6,4,1,1,1,1,1],95),([8,6,4,3,2],-185)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8341796,node7677056x8341796,node8265856x8341796,node5382272x8341796,by simp⟩

theorem pass133468744 : sourceCheck [4,3,3,3,3,3,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133468744]
  decide +kernel

theorem node15018x15012 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x15012 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,2,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x120100 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,2,2,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([5,2,2,1,1,1,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15012,node16208x15012,by simp⟩

theorem node959632x960804 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,2,2,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x120100,by simp⟩

theorem node2026x1876 : directEndpoint [2,2,2,1,1,1,1,1] [3,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x1876 : directEndpoint [4,1,1,1,1,1,1,1] [3,2,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x1876 : directEndpoint [4,3,2,1,1] [3,2,2,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x15012 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-3),([4,1,1,1,1,1,1,1],2),([4,3,2,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1876,node2040x1876,node1864x1876,by simp⟩

theorem node120136x120100 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,2,2,2,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([4,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15012,node16200x15012,by simp⟩

theorem node14864x15012 : directEndpoint [5,5,2,1,1] [3,3,2,2,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x120100 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,2,2,2,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],0),([5,2,2,1,1,1,1,1],-5),([5,5,2,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x15012,node16208x15012,node14864x15012,by simp⟩

theorem node961040x960804 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,3,3,2,2,2,1,1] = (-17 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],3),([5,2,2,2,2,2,1,1],-8),([5,5,2,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x120100,node120144x120100,node129552x120100,by simp⟩

theorem node7676432x7686436 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,3,3,2,2,2,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([5,5,2,2,2,2,1,1],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x960804,node961040x960804,by simp⟩

theorem node14976x15012 : directEndpoint [8,2,2,1,1] [3,3,2,2,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x120100 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,2,2,2,1,1] = (-7 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-5),([8,2,2,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x15012,node14976x15012,by simp⟩

theorem node961152x960804 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,3,3,2,2,2,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-8),([8,2,2,1,1,1,1,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x120100,node129664x120100,by simp⟩

theorem node7677056x7686436 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,3,3,2,2,2,1,1] = (-23 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([8,2,2,2,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x960804,node961152x960804,by simp⟩

theorem node130176x120100 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,2,2,2,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x120100 : directEndpoint [8,6,1,1,1] [3,3,3,2,2,2,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x960804 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,3,3,2,2,2,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],7),([8,6,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x120100,node123008x120100,by simp⟩

theorem node925824x960804 : directEndpoint [8,6,4,1,1] [3,3,3,3,2,2,2,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x7686436 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,3,3,2,2,2,1,1] = (23 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],15),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x960804,node925824x960804,by simp⟩

theorem node87168x120100 : directEndpoint [8,3,2,2,2] [3,3,3,2,2,2,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x120100 : directEndpoint [8,6,2,1] [3,3,3,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x960804 : directEndpoint [8,6,2,2,2] [3,3,3,3,2,2,2,1,1] = (17 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],6),([8,6,1,1,1],8),([8,6,2,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x120100,node123008x120100,node106624x120100,by simp⟩

theorem node5382272x7686436 : directEndpoint [8,6,4,3,2] [3,3,3,3,3,2,2,2,1,1] = (-25 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],17),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x960804,node925824x960804,by simp⟩

theorem node122822784x122982984 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,3,3,2,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],25),([8,3,3,3,2,2,1,1],-23),([8,6,4,1,1,1,1,1],23),([8,6,4,3,2],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x7686436,node7677056x7686436,node8265856x7686436,node5382272x7686436,by simp⟩

theorem pass122982984 : sourceCheck [4,3,3,3,3,3,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122982984]
  decide +kernel

theorem node15018x15652 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,3,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x15652 : directEndpoint [5,2,2,1,1,1,1,1] [3,3,3,2,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120144x125220 : directEndpoint [5,2,2,2,2,2,1,1] [3,3,3,3,2,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([5,2,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15652,node16208x15652,by simp⟩

theorem node959632x1001764 : directEndpoint [5,3,3,3,2,2,1,1] [3,3,3,3,3,2,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x125220,by simp⟩

theorem node2026x1956 : directEndpoint [2,2,2,1,1,1,1,1] [3,3,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x1956 : directEndpoint [4,1,1,1,1,1,1,1] [3,3,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1864x1956 : directEndpoint [4,3,2,1,1] [3,3,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16200x15652 : directEndpoint [4,3,2,1,1,1,1,1] [3,3,3,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-2),([4,1,1,1,1,1,1,1],0),([4,3,2,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1956,node2040x1956,node1864x1956,by simp⟩

theorem node120136x125220 : directEndpoint [4,3,2,2,2,2,1,1] [3,3,3,3,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([4,3,2,1,1,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15652,node16200x15652,by simp⟩

theorem node14864x15652 : directEndpoint [5,5,2,1,1] [3,3,3,2,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x125220 : directEndpoint [5,5,2,1,1,1,1,1] [3,3,3,3,2,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],2),([5,2,2,1,1,1,1,1],-3),([5,5,2,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x15652,node16208x15652,node14864x15652,by simp⟩

theorem node961040x1001764 : directEndpoint [5,5,2,2,2,2,1,1] [3,3,3,3,3,2,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],4),([5,2,2,2,2,2,1,1],-5),([5,5,2,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x125220,node120144x125220,node129552x125220,by simp⟩

theorem node7676432x8014116 : directEndpoint [5,5,4,3,2,2,1,1] [3,3,3,3,3,3,2,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-5),([5,5,2,2,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1001764,node961040x1001764,by simp⟩

theorem node14976x15652 : directEndpoint [8,2,2,1,1] [3,3,3,2,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x125220 : directEndpoint [8,2,2,1,1,1,1,1] [3,3,3,3,2,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-3),([8,2,2,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x15652,node14976x15652,by simp⟩

theorem node961152x1001764 : directEndpoint [8,2,2,2,2,2,1,1] [3,3,3,3,3,2,1,1,1] = (-9 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-5),([8,2,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x125220,node129664x125220,by simp⟩

theorem node7677056x8014116 : directEndpoint [8,3,3,3,2,2,1,1] [3,3,3,3,3,3,2,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-5),([8,2,2,2,2,2,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1001764,node961152x1001764,by simp⟩

theorem node130176x125220 : directEndpoint [8,3,1,1,1,1,1,1] [3,3,3,3,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123008x125220 : directEndpoint [8,6,1,1,1] [3,3,3,3,2,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1001764 : directEndpoint [8,6,1,1,1,1,1,1] [3,3,3,3,3,2,1,1,1] = (9 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1,1,1,1],4),([8,6,1,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130176x125220,node123008x125220,by simp⟩

theorem node925824x1001764 : directEndpoint [8,6,4,1,1] [3,3,3,3,3,2,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8014116 : directEndpoint [8,6,4,1,1,1,1,1] [3,3,3,3,3,3,2,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([8,6,1,1,1,1,1,1],9),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1040512x1001764,node925824x1001764,by simp⟩

theorem node87168x125220 : directEndpoint [8,3,2,2,2] [3,3,3,3,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x125220 : directEndpoint [8,6,2,1] [3,3,3,3,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1001764 : directEndpoint [8,6,2,2,2] [3,3,3,3,3,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2],6),([8,6,1,1,1],5),([8,6,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87168x125220,node123008x125220,node106624x125220,by simp⟩

theorem node5382272x8014116 : directEndpoint [8,6,4,3,2] [3,3,3,3,3,3,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2],15),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node696448x1001764,node925824x1001764,by simp⟩

theorem node122822784x128225864 : directEndpoint [8,6,4,3,2,2,1,1] [4,3,3,3,3,3,3,2,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],20),([8,3,3,3,2,2,1,1],-14),([8,6,4,1,1,1,1,1],14),([8,6,4,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8014116,node7677056x8014116,node8265856x8014116,node5382272x8014116,by simp⟩

theorem pass128225864 : sourceCheck [4,3,3,3,3,3,3,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128225864]
  decide +kernel

#print axioms pass128225864
end
end KiwiLean.S0047.FiniteAtlas27
