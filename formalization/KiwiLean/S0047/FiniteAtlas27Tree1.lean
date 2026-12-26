import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree0

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node120136x131070 : directEndpoint [4,3,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-141050 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node127560x131070 : directEndpoint [4,3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-113750 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node86600x131070 : directEndpoint [4,3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-76076 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node479816x524282 : directEndpoint [4,3,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (330876 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-141050),([4,3,3,3,1,1,1,1],-113750),([4,3,3,3,2,2],-76076)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131070,node127560x131070,node86600x131070,by simp⟩

theorem node129160x131070 : directEndpoint [4,4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-48412 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node116872x131070 : directEndpoint [4,4,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-54054 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node510088x524282 : directEndpoint [4,4,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (119392 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],-113750),([4,4,4,1,1,1,1,1],-48412),([4,4,4,3,1,1],-54054)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x131070,node129160x131070,node116872x131070,by simp⟩

theorem node84104x131070 : directEndpoint [4,4,4,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-30030 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346248x524282 : directEndpoint [4,4,4,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (100100 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-76076),([4,4,4,3,1,1],-54054),([4,4,4,3,2],-30030)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x131070,node116872x131070,node84104x131070,by simp⟩

theorem node1919112x2097130 : directEndpoint [4,4,4,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-550368 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],330876),([4,4,4,3,1,1,1,1],119392),([4,4,4,3,2,2],100100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524282,node510088x524282,node346248x524282,by simp⟩

theorem node129552x131070 : directEndpoint [5,5,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-70980 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123408x131070 : directEndpoint [5,5,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (8008 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x524282 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-30576 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-48412),([5,5,2,1,1,1,1,1],-70980),([5,5,4,1,1,1],8008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131070,node129552x131070,node123408x131070,by simp⟩

theorem node467472x524282 : directEndpoint [5,5,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (32032 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040336x2097130 : directEndpoint [5,5,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-182000 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],119392),([5,5,4,1,1,1,1,1],-30576),([5,5,4,3,1,1],32032)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x524282,node516624x524282,node467472x524282,by simp⟩

theorem node336400x524282 : directEndpoint [5,5,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (60060 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1384976x2097130 : directEndpoint [5,5,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-72072 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],100100),([5,5,4,3,1,1],32032),([5,5,4,3,2],60060)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x524282,node467472x524282,node336400x524282,by simp⟩

theorem node7676432x8388522 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (804440 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-550368),([5,5,4,3,1,1,1,1],-182000),([5,5,4,3,2,2],-72072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2097130,node2040336x2097130,node1384976x2097130,by simp⟩

theorem node128288x131070 : directEndpoint [6,3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-173250 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87328x131070 : directEndpoint [6,3,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-58968 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480544x524282 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (91168 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-141050),([6,3,2,2,1,1,1,1],-173250),([6,3,2,2,2,2],-58968)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131070,node128288x131070,node87328x131070,by simp⟩

theorem node129312x131070 : directEndpoint [6,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-100100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node117024x131070 : directEndpoint [6,3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-35100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node510240x524282 : directEndpoint [6,3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5500 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1,1,1,1],-113750),([6,3,2,2,1,1,1,1],-173250),([6,3,3,1,1,1,1,1],-100100),([6,3,3,3,1,1],-35100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127560x131070,node128288x131070,node129312x131070,node117024x131070,by simp⟩

theorem node84256x131070 : directEndpoint [6,3,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-8008 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node346400x524282 : directEndpoint [6,3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (9984 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2],-76076),([6,3,2,2,2,2],-58968),([6,3,3,3,1,1],-35100),([6,3,3,3,2],-8008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86600x131070,node87328x131070,node117024x131070,node84256x131070,by simp⟩

theorem node1919264x2097130 : directEndpoint [6,3,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (235224 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],330876),([6,3,2,2,2,2,1,1],91168),([6,3,3,3,1,1,1,1],-5500),([6,3,3,3,2,2],9984)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524282,node480544x524282,node510240x524282,node346400x524282,by simp⟩

theorem node129568x131070 : directEndpoint [6,4,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-117612 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node123424x131070 : directEndpoint [6,4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (35100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516640x524282 : directEndpoint [6,4,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-101024 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-48412),([6,3,3,1,1,1,1,1],-100100),([6,4,2,1,1,1,1,1],-117612),([6,4,4,1,1,1],35100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131070,node129312x131070,node129568x131070,node123424x131070,by simp⟩

theorem node74272x131070 : directEndpoint [6,4,4,3] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (54054 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node467488x524282 : directEndpoint [6,4,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-37908 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1],-54054),([6,3,3,3,1,1],-35100),([6,4,4,1,1,1],35100),([6,4,4,3],54054)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node116872x131070,node117024x131070,node123424x131070,node74272x131070,by simp⟩

theorem node2040352x2097130 : directEndpoint [6,4,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (61776 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1,1,1,1],119392),([6,3,3,3,1,1,1,1],-5500),([6,4,4,1,1,1,1,1],-101024),([6,4,4,3,1,1],-37908)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510088x524282,node510240x524282,node516640x524282,node467488x524282,by simp⟩

theorem node336416x524282 : directEndpoint [6,4,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (32032 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1384992x2097130 : directEndpoint [6,4,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (160056 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2],100100),([6,3,3,3,2,2],9984),([6,4,4,3,1,1],-37908),([6,4,4,3,2],32032)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346248x524282,node346400x524282,node467488x524282,node336416x524282,by simp⟩

theorem node7676448x8388522 : directEndpoint [6,4,4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1007424 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-550368),([6,3,3,3,2,2,1,1],235224),([6,4,4,3,1,1,1,1],61776),([6,4,4,3,2,2],160056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2097130,node1919264x2097130,node2040352x2097130,node1384992x2097130,by simp⟩

theorem node124960x131070 : directEndpoint [6,6,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (58968 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node518176x524282 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-105600 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-70980),([6,4,2,1,1,1,1,1],-117612),([6,6,2,1,1,1],58968)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131070,node129568x131070,node124960x131070,by simp⟩

theorem node100384x131070 : directEndpoint [6,6,4,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (76076 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node493600x524282 : directEndpoint [6,6,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (9984 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1],8008),([6,4,4,1,1,1],35100),([6,6,2,1,1,1],58968),([6,6,4,1],76076)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123408x131070,node123424x131070,node124960x131070,node100384x131070,by simp⟩

theorem node2066464x2097130 : directEndpoint [6,6,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-186032 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-30576),([6,4,4,1,1,1,1,1],-101024),([6,6,2,1,1,1,1,1],-105600),([6,6,4,1,1,1],9984)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524282,node516640x524282,node518176x524282,node493600x524282,by simp⟩

theorem node296992x524282 : directEndpoint [6,6,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (100100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1869856x2097130 : directEndpoint [6,6,4,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-160056 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1],32032),([6,4,4,3,1,1],-37908),([6,6,4,1,1,1],9984),([6,6,4,3],100100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467472x524282,node467488x524282,node493600x524282,node296992x524282,by simp⟩

theorem node8161312x8388522 : directEndpoint [6,6,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (217800 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1,1,1],-182000),([6,4,4,3,1,1,1,1],61776),([6,6,4,1,1,1,1,1],-186032),([6,6,4,3,1,1],-160056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040336x2097130,node2040352x2097130,node2066464x2097130,node1869856x2097130,by simp⟩

theorem node1345568x2097130 : directEndpoint [6,6,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (72072 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],60060),([6,4,4,3,2],32032),([6,6,4,3],100100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524282,node336416x524282,node296992x524282,by simp⟩

theorem node5539872x8388522 : directEndpoint [6,6,4,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (464256 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2],-72072),([6,4,4,3,2,2],160056),([6,6,4,3,1,1],-160056),([6,6,4,3,2],72072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384976x2097130,node1384992x2097130,node1869856x2097130,node1345568x2097130,by simp⟩

theorem node30705696x33554090 : directEndpoint [6,6,4,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2493920 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],804440),([6,4,4,3,2,2,1,1],-1007424),([6,6,4,3,1,1,1,1],217800),([6,6,4,3,2,2],464256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8388522,node7676448x8388522,node8161312x8388522,node5539872x8388522,by simp⟩

theorem node130176x131070 : directEndpoint [8,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2002 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node119936x131070 : directEndpoint [8,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (117612 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node513152x524282 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-292864 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],-173250),([8,3,1,1,1,1,1,1],2002),([8,3,2,2,1,1],117612)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x131070,node130176x131070,node119936x131070,by simp⟩

theorem node87168x131070 : directEndpoint [8,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (70980 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node349312x524282 : directEndpoint [8,3,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-105600 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],-58968),([8,3,2,2,1,1],117612),([8,3,2,2,2],70980)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x131070,node119936x131070,node87168x131070,by simp⟩

theorem node1922176x2097130 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (489632 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],91168),([8,3,2,2,1,1,1,1],-292864),([8,3,2,2,2,2],-105600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x524282,node513152x524282,node349312x524282,by simp⟩

theorem node129664x131070 : directEndpoint [8,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2002 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124032x131070 : directEndpoint [8,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (100100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x524282 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-196196 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],-100100),([8,2,2,1,1,1,1,1],-2002),([8,3,1,1,1,1,1,1],2002),([8,3,3,1,1,1],100100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x131070,node129664x131070,node130176x131070,node124032x131070,by simp⟩

theorem node74880x131070 : directEndpoint [8,3,3,3] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (48412 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node468096x524282 : directEndpoint [8,3,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-101024 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1],-35100),([8,3,2,2,1,1],117612),([8,3,3,1,1,1],100100),([8,3,3,3],48412)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node117024x131070,node119936x131070,node124032x131070,node74880x131070,by simp⟩

theorem node2040960x2097130 : directEndpoint [8,3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (192192 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1,1,1,1],-5500),([8,3,2,2,1,1,1,1],-292864),([8,3,3,1,1,1,1,1],-196196),([8,3,3,3,1,1],-101024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node510240x524282,node513152x524282,node517248x524282,node468096x524282,by simp⟩

theorem node337024x524282 : directEndpoint [8,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-30576 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1385600x2097130 : directEndpoint [8,3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (186032 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2],9984),([8,3,2,2,2,2],-105600),([8,3,3,3,1,1],-101024),([8,3,3,3,2],-30576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node346400x524282,node349312x524282,node468096x524282,node337024x524282,by simp⟩

theorem node7677056x8388522 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-632632 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],235224),([8,3,2,2,2,2,1,1],489632),([8,3,3,3,1,1,1,1],192192),([8,3,3,3,2,2],186032)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2097130,node1922176x2097130,node2040960x2097130,node1385600x2097130,by simp⟩

theorem node125056x131070 : directEndpoint [8,4,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (173250 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node518272x524282 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-292864 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],-117612),([8,2,2,1,1,1,1,1],-2002),([8,4,2,1,1,1],173250)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x131070,node129664x131070,node125056x131070,by simp⟩

theorem node100480x131070 : directEndpoint [8,4,4,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (113750 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node493696x524282 : directEndpoint [8,4,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5500 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1],35100),([8,3,3,1,1,1],100100),([8,4,2,1,1,1],173250),([8,4,4,1],113750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node123424x131070,node124032x131070,node125056x131070,node100480x131070,by simp⟩

theorem node2066560x2097130 : directEndpoint [8,4,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-192192 : ℤ) := by
  refine certified_endpoint [([6,4,4,1,1,1,1,1],-101024),([8,3,3,1,1,1,1,1],-196196),([8,4,2,1,1,1,1,1],-292864),([8,4,4,1,1,1],-5500)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516640x524282,node517248x524282,node518272x524282,node493696x524282,by simp⟩

theorem node297088x524282 : directEndpoint [8,4,4,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (119392 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1869952x2097130 : directEndpoint [8,4,4,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-61776 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1],-37908),([8,3,3,3,1,1],-101024),([8,4,4,1,1,1],-5500),([8,4,4,3],119392)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node467488x524282,node468096x524282,node493696x524282,node297088x524282,by simp⟩

theorem node8161408x8388522 : directEndpoint [8,4,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-260832 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1,1,1],61776),([8,3,3,3,1,1,1,1],192192),([8,4,4,1,1,1,1,1],-192192),([8,4,4,3,1,1],-61776)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040352x2097130,node2040960x2097130,node2066560x2097130,node1869952x2097130,by simp⟩

theorem node1345664x2097130 : directEndpoint [8,4,4,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (182000 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2],32032),([8,3,3,3,2],-30576),([8,4,4,3],119392)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336416x524282,node337024x524282,node297088x524282,by simp⟩

theorem node5539968x8388522 : directEndpoint [8,4,4,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (217800 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2],160056),([8,3,3,3,2,2],186032),([8,4,4,3,1,1],-61776),([8,4,4,3,2],182000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384992x2097130,node1385600x2097130,node1869952x2097130,node1345664x2097130,by simp⟩

theorem node30705792x33554090 : directEndpoint [8,4,4,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-331760 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2,1,1],-1007424),([8,3,3,3,2,2,1,1],-632632),([8,4,4,3,1,1,1,1],-260832),([8,4,4,3,2,2],217800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676448x8388522,node7677056x8388522,node8161408x8388522,node5539968x8388522,by simp⟩

theorem node499840x524282 : directEndpoint [8,6,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (91168 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2097130 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-489632 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],-105600),([8,4,2,1,1,1,1,1],-292864),([8,6,2,1,1,1],91168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x524282,node518272x524282,node499840x524282,by simp⟩

theorem node401536x524282 : directEndpoint [8,6,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (330876 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1974400x2097130 : directEndpoint [8,6,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-235224 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1],9984),([8,4,4,1,1,1],-5500),([8,6,2,1,1,1],91168),([8,6,4,1],330876)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493600x524282,node493696x524282,node499840x524282,node401536x524282,by simp⟩

theorem node8265856x8388522 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-632632 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],-186032),([8,4,4,1,1,1,1,1],-192192),([8,6,2,1,1,1,1,1],-489632),([8,6,4,1,1,1],-235224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2097130,node2066560x2097130,node2072704x2097130,node1974400x2097130,by simp⟩

theorem node1187968x2097130 : directEndpoint [8,6,4,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (550368 : ℤ) := by
  refine certified_endpoint [([6,6,4,3],100100),([8,4,4,3],119392),([8,6,4,1],330876)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node296992x524282,node297088x524282,node401536x524282,by simp⟩

theorem node7479424x8388522 : directEndpoint [8,6,4,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1007424 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1],-160056),([8,4,4,3,1,1],-61776),([8,6,4,1,1,1],-235224),([8,6,4,3],550368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1869856x2097130,node1869952x2097130,node1974400x2097130,node1187968x2097130,by simp⟩

theorem node32645248x33554090 : directEndpoint [8,6,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (331760 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1,1,1],217800),([8,4,4,3,1,1,1,1],-260832),([8,6,4,1,1,1,1,1],-632632),([8,6,4,3,1,1],-1007424)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8161312x8388522,node8161408x8388522,node8265856x8388522,node7479424x8388522,by simp⟩

theorem node5382272x8388522 : directEndpoint [8,6,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (804440 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2],72072),([8,4,4,3,2],182000),([8,6,4,3],550368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1345568x2097130,node1345664x2097130,node1187968x2097130,by simp⟩

theorem node22159488x33554090 : directEndpoint [8,6,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2493920 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2],464256),([8,4,4,3,2,2],217800),([8,6,4,3,1,1],-1007424),([8,6,4,3,2],804440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5539872x8388522,node5539968x8388522,node7479424x8388522,node5382272x8388522,by simp⟩

theorem node122822784x134216362 : directEndpoint [8,6,4,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5651360 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2,1,1],-2493920),([8,4,4,3,2,2,1,1],-331760),([8,6,4,3,1,1,1,1],331760),([8,6,4,3,2,2],2493920)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30705696x33554090,node30705792x33554090,node32645248x33554090,node22159488x33554090,by simp⟩

theorem pass134216362 : sourceCheck [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134216362]
  decide +kernel

#print axioms pass134216362
end
end KiwiLean.S0047.FiniteAtlas27
