import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree3

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node108836x131070 : directEndpoint [3,3,3,3,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-50050 : ℤ) := by
  decide +kernel

theorem node109192x131070 : directEndpoint [4,4,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-110110 : ℤ) := by
  decide +kernel

theorem node124040x131070 : directEndpoint [4,4,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-128128 : ℤ) := by
  decide +kernel

theorem node435336x524282 : directEndpoint [4,4,3,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (288288 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-50050),([4,4,2,2,2,2,1],-110110),([4,4,3,3,1,1,1],-128128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x131070,node109192x131070,node124040x131070,by simp⟩

theorem node109128x131070 : directEndpoint [4,3,3,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-162162 : ℤ) := by
  decide +kernel

theorem node125064x131070 : directEndpoint [4,4,4,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-98098 : ℤ) := by
  decide +kernel

theorem node436360x524282 : directEndpoint [4,4,4,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (150150 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-162162),([4,4,2,2,2,2,1],-110110),([4,4,4,2,1,1,1],-98098)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131070,node109192x131070,node125064x131070,by simp⟩

theorem node100488x131070 : directEndpoint [4,4,4,4,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6006 : ℤ) := by
  decide +kernel

theorem node493704x524282 : directEndpoint [4,4,4,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (36036 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-128128),([4,4,4,2,1,1,1],-98098),([4,4,4,4,1],-6006)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x131070,node125064x131070,node100488x131070,by simp⟩

theorem node1738888x2097130 : directEndpoint [4,4,4,4,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-174174 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],288288),([4,4,4,2,2,2,1],150150),([4,4,4,4,1,1,1],36036)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x524282,node436360x524282,node493704x524282,by simp⟩

theorem node109200x131070 : directEndpoint [5,3,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-159250 : ℤ) := by
  decide +kernel

theorem node124048x131070 : directEndpoint [5,3,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-136500 : ℤ) := by
  decide +kernel

theorem node435344x524282 : directEndpoint [5,3,3,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (245700 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-50050),([5,3,2,2,2,2,1],-159250),([5,3,3,3,1,1,1],-136500)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x131070,node109200x131070,node124048x131070,by simp⟩

theorem node125456x131070 : directEndpoint [5,5,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-87360 : ℤ) := by
  decide +kernel

theorem node436752x524282 : directEndpoint [5,5,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (38220 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1],-110110),([5,3,2,2,2,2,1],-159250),([5,5,2,2,1,1,1],-87360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109192x131070,node109200x131070,node125456x131070,by simp⟩

theorem node127504x131070 : directEndpoint [5,5,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-58968 : ℤ) := by
  decide +kernel

theorem node102928x131070 : directEndpoint [5,5,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  decide +kernel

theorem node496144x524282 : directEndpoint [5,5,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-128128),([5,3,3,3,1,1,1],-136500),([5,5,2,2,1,1,1],-87360),([5,5,3,1,1,1,1],-58968),([5,5,3,3,1],20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x131070,node124048x131070,node125456x131070,node127504x131070,node102928x131070,by simp⟩

theorem node1741328x2097130 : directEndpoint [5,5,3,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-80808 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],288288),([5,3,3,3,2,2,1],245700),([5,5,2,2,2,2,1],38220),([5,5,3,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x524282,node435344x524282,node436752x524282,node496144x524282,by simp⟩

theorem node107024x131070 : directEndpoint [5,5,4,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (50050 : ℤ) := by
  decide +kernel

theorem node500240x524282 : directEndpoint [5,5,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-39312 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1,1,1],-98098),([5,5,2,2,1,1,1],-87360),([5,5,4,2,1],50050)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125064x131070,node125456x131070,node107024x131070,by simp⟩

theorem node1745424x2097130 : directEndpoint [5,5,4,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-72618 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,2,1],150150),([5,5,2,2,2,2,1],38220),([5,5,4,2,1,1,1],-39312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node436360x524282,node436752x524282,node500240x524282,by simp⟩

theorem node401936x524282 : directEndpoint [5,5,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (36036 : ℤ) := by
  decide +kernel

theorem node1974800x2097130 : directEndpoint [5,5,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-111384 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1,1,1],36036),([5,5,3,3,1,1,1],0),([5,5,4,2,1,1,1],-39312),([5,5,4,4,1],36036)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493704x524282,node496144x524282,node500240x524282,node401936x524282,by simp⟩

theorem node6955536x8388522 : directEndpoint [5,5,4,4,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (293748 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,2,1],-174174),([5,5,3,3,2,2,1],-80808),([5,5,4,2,2,2,1],-72618),([5,5,4,4,1,1,1],-111384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1738888x2097130,node1741328x2097130,node1745424x2097130,node1974800x2097130,by simp⟩

theorem node1745984x2097130 : directEndpoint [7,4,3,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (878592 : ℤ) := by
  decide +kernel

theorem node2003008x2097130 : directEndpoint [7,6,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-878592 : ℤ) := by
  decide +kernel

theorem node6983744x8388522 : directEndpoint [7,6,3,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1757184 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2,2,1],878592),([7,6,3,2,1,1,1],-878592)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1745984x2097130,node2003008x2097130,by simp⟩

theorem node332048x524282 : directEndpoint [5,4,4,4,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (36036 : ℤ) := by
  decide +kernel

theorem node336960x524282 : directEndpoint [7,4,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-39312 : ℤ) := by
  decide +kernel

theorem node86288x131070 : directEndpoint [5,4,4,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20020 : ℤ) := by
  decide +kernel

theorem node86592x131070 : directEndpoint [7,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (58968 : ℤ) := by
  decide +kernel

theorem node87104x131070 : directEndpoint [7,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (87360 : ℤ) := by
  decide +kernel

theorem node115776x131070 : directEndpoint [7,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (136500 : ℤ) := by
  decide +kernel

theorem node83008x131070 : directEndpoint [7,4,4,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (128128 : ℤ) := by
  decide +kernel

theorem node345152x524282 : directEndpoint [7,4,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2],-20020),([7,3,3,2,2],58968),([7,4,2,2,2],87360),([7,4,4,1,1],136500),([7,4,4,2],128128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86288x131070,node86592x131070,node87104x131070,node115776x131070,node83008x131070,by simp⟩

theorem node279616x524282 : directEndpoint [7,4,4,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (36036 : ℤ) := by
  decide +kernel

theorem node1328192x2097130 : directEndpoint [7,4,4,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (111384 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2],36036),([7,4,3,3,2],-39312),([7,4,4,2,2],0),([7,4,4,4],36036)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node332048x524282,node336960x524282,node345152x524282,node279616x524282,by simp⟩

theorem node348224x524282 : directEndpoint [7,6,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (38220 : ℤ) := by
  decide +kernel

theorem node299072x524282 : directEndpoint [7,6,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (150150 : ℤ) := by
  decide +kernel

theorem node1347648x2097130 : directEndpoint [7,6,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (72618 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2],-39312),([7,6,2,2,2],38220),([7,6,3,3],150150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336960x524282,node348224x524282,node299072x524282,by simp⟩

theorem node462912x524282 : directEndpoint [7,6,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (245700 : ℤ) := by
  decide +kernel

theorem node331840x524282 : directEndpoint [7,6,4,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (288288 : ℤ) := by
  decide +kernel

theorem node1380416x2097130 : directEndpoint [7,6,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (80808 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2],0),([7,6,2,2,2],38220),([7,6,4,1,1],245700),([7,6,4,2],288288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node345152x524282,node348224x524282,node462912x524282,node331840x524282,by simp⟩

theorem node1118272x2097130 : directEndpoint [7,6,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (174174 : ℤ) := by
  refine certified_endpoint [([7,4,4,4],36036),([7,6,3,3],150150),([7,6,4,2],288288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node279616x524282,node299072x524282,node331840x524282,by simp⟩

theorem node5312576x8388522 : directEndpoint [7,6,4,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (293748 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2],111384),([7,6,3,3,2],72618),([7,6,4,2,2],80808),([7,6,4,4],174174)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1328192x2097130,node1347648x2097130,node1380416x2097130,node1118272x2097130,by simp⟩

theorem node55644224x67108180 : directEndpoint [7,6,4,4,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2344680 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],293748),([7,6,3,2,2,2,1],1757184),([7,6,4,4,2],293748)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8388522,node6983744x8388522,node5312576x8388522,by simp⟩

theorem pass67108180 : sourceCheck [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67108180]
  decide +kernel

#print axioms pass67108180
end
end KiwiLean.S0047.FiniteAtlas26
