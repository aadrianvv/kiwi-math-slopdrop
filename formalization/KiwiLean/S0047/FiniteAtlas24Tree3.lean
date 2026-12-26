import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data
import KiwiLean.S0047.FiniteAtlas24Tree2

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node3754x2730 : directEndpoint [2,2,2,2,2,1,1] [2,2,2,2,2,2] = (-15 : ℤ) := by
  decide +kernel

theorem node4004x2730 : directEndpoint [3,3,2,1,1,1,1] [2,2,2,2,2,2] = (-15 : ℤ) := by
  decide +kernel

theorem node2724x2730 : directEndpoint [3,3,2,2,2] [2,2,2,2,2,2] = (-40 : ℤ) := by
  decide +kernel

theorem node15012x10922 : directEndpoint [3,3,2,2,2,1,1] [2,2,2,2,2,2,2] = (70 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-15),([3,3,2,1,1,1,1],-15),([3,3,2,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x2730,node4004x2730,node2724x2730,by simp⟩

theorem node10532x10922 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,2,2] = (70 : ℤ) := by
  decide +kernel

theorem node59684x43690 : directEndpoint [3,3,3,3,2,1,1] [2,2,2,2,2,2,2,2] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],70),([3,3,3,3,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x10922,node10532x10922,by simp⟩

theorem node4008x2730 : directEndpoint [4,2,2,1,1,1,1] [2,2,2,2,2,2] = (24 : ℤ) := by
  decide +kernel

theorem node2728x2730 : directEndpoint [4,2,2,2,2] [2,2,2,2,2,2] = (45 : ℤ) := by
  decide +kernel

theorem node15016x10922 : directEndpoint [4,2,2,2,2,1,1] [2,2,2,2,2,2,2] = (-84 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-15),([4,2,2,1,1,1,1],24),([4,2,2,2,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x2730,node4008x2730,node2728x2730,by simp⟩

theorem node3720x2730 : directEndpoint [4,4,2,1,1] [2,2,2,2,2,2] = (-45 : ℤ) := by
  decide +kernel

theorem node16008x10922 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,2,2,2,2] = (84 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-15),([4,2,2,1,1,1,1],24),([4,4,2,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x2730,node4008x2730,node3720x2730,by simp⟩

theorem node2696x2730 : directEndpoint [4,4,2,2] [2,2,2,2,2,2] = (80 : ℤ) := by
  decide +kernel

theorem node10888x10922 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-40),([4,2,2,2,2],45),([4,4,2,1,1],-45),([4,4,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x2730,node2728x2730,node3720x2730,node2696x2730,by simp⟩

theorem node60040x43690 : directEndpoint [4,4,2,2,2,1,1] [2,2,2,2,2,2,2,2] = (-448 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],70),([4,2,2,2,2,1,1],-84),([4,4,2,1,1,1,1],84),([4,4,2,2,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x10922,node15016x10922,node16008x10922,node10888x10922,by simp⟩

theorem node9352x10922 : directEndpoint [4,4,3,3] [2,2,2,2,2,2,2] = (-140 : ℤ) := by
  decide +kernel

theorem node42120x43690 : directEndpoint [4,4,3,3,2] [2,2,2,2,2,2,2,2] = (-420 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],70),([4,4,2,2,2],210),([4,4,3,3],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x10922,node10888x10922,node9352x10922,by simp⟩

theorem node238728x174762 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,2,2,2,2,2,2] = (1008 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],-140),([4,4,2,2,2,1,1],-448),([4,4,3,3,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x43690,node60040x43690,node42120x43690,by simp⟩

theorem node4040x2730 : directEndpoint [4,3,1,1,1,1,1] [2,2,2,2,2,2] = (-9 : ℤ) := by
  decide +kernel

theorem node3656x2730 : directEndpoint [4,3,3,1,1] [2,2,2,2,2,2] = (30 : ℤ) := by
  decide +kernel

theorem node15944x10922 : directEndpoint [4,3,3,1,1,1,1] [2,2,2,2,2,2,2] = (-63 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1],24),([4,3,1,1,1,1,1],-9),([4,3,3,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4008x2730,node4040x2730,node3656x2730,by simp⟩

theorem node10824x10922 : directEndpoint [4,3,3,2,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem node59976x43690 : directEndpoint [4,3,3,2,2,1,1] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],-84),([4,3,3,1,1,1,1],-63),([4,3,3,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x10922,node15944x10922,node10824x10922,by simp⟩

theorem node14472x10922 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem node63624x43690 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-63),([4,4,2,1,1,1,1],84),([4,4,4,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x10922,node16008x10922,node14472x10922,by simp⟩

theorem node10376x10922 : directEndpoint [4,4,4,2] [2,2,2,2,2,2,2] = (140 : ℤ) := by
  decide +kernel

theorem node43144x43690 : directEndpoint [4,4,4,2,2] [2,2,2,2,2,2,2,2] = (560 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-105),([4,4,2,2,2],210),([4,4,4,1,1],-105),([4,4,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x10922,node10888x10922,node14472x10922,node10376x10922,by simp⟩

theorem node239752x174762 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (-1512 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],252),([4,4,2,2,2,1,1],-448),([4,4,4,1,1,1,1],252),([4,4,4,2,2],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x43690,node60040x43690,node63624x43690,node43144x43690,by simp⟩

theorem node34952x43690 : directEndpoint [4,4,4,4] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-140),([4,4,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x10922,node10376x10922,by simp⟩

theorem node166024x174762 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,2,2,2,2] = (1260 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],-420),([4,4,4,2,2],560),([4,4,4,4],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x43690,node43144x43690,node34952x43690,by simp⟩

theorem node952456x699050 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-3780 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],1008),([4,4,4,2,2,1,1],-1512),([4,4,4,4,2],1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x174762,node239752x174762,node166024x174762,by simp⟩

theorem node16016x10922 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,2,2,2,2] = (-35 : ℤ) := by
  decide +kernel

theorem node10896x10922 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem node60048x43690 : directEndpoint [5,3,2,2,2,1,1] [2,2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],70),([5,3,2,1,1,1,1],-35),([5,3,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x10922,node16016x10922,node10896x10922,by simp⟩

theorem node9360x10922 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  decide +kernel

theorem node42128x43690 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],70),([5,3,2,2,2],-105),([5,3,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x10922,node10896x10922,node9360x10922,by simp⟩

theorem node238736x174762 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],-140),([5,3,2,2,2,1,1],210),([5,3,3,3,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x43690,node60048x43690,node42128x43690,by simp⟩

theorem node14864x10922 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  decide +kernel

theorem node64016x43690 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,2,2,2,2] = (-224 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],84),([5,3,2,1,1,1,1],-35),([5,5,2,1,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x10922,node16016x10922,node14864x10922,by simp⟩

theorem node10768x10922 : directEndpoint [5,5,2,2] [2,2,2,2,2,2,2] = (-210 : ℤ) := by
  decide +kernel

theorem node43536x43690 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],210),([5,3,2,2,2],-105),([5,5,2,1,1],105),([5,5,2,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x10922,node10896x10922,node14864x10922,node10768x10922,by simp⟩

theorem node240144x174762 : directEndpoint [5,5,2,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (1512 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,1,1],-448),([5,3,2,2,2,1,1],210),([5,5,2,1,1,1,1],-224),([5,5,2,2,2],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60040x43690,node60048x43690,node64016x43690,node43536x43690,by simp⟩

theorem node12816x10922 : directEndpoint [5,5,3,1] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  decide +kernel

theorem node37392x43690 : directEndpoint [5,5,3,3] [2,2,2,2,2,2,2,2] = (560 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-140),([5,3,3,3],105),([5,5,2,2],-210),([5,5,3,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x10922,node9360x10922,node10768x10922,node12816x10922,by simp⟩

theorem node168464x174762 : directEndpoint [5,5,3,3,2] [2,2,2,2,2,2,2,2,2] = (1890 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],-420),([5,3,3,3,2],280),([5,5,2,2,2],-630),([5,5,3,3],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x43690,node42128x43690,node43536x43690,node37392x43690,by simp⟩

theorem node954896x699050 : directEndpoint [5,5,3,3,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-5040 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],1008),([5,3,3,3,2,1,1],-630),([5,5,2,2,2,1,1],1512),([5,5,3,3,2],1890)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x174762,node238736x174762,node240144x174762,node168464x174762,by simp⟩

theorem node8720x10922 : directEndpoint [5,5,4] [2,2,2,2,2,2,2] = (-70 : ℤ) := by
  decide +kernel

theorem node57872x43690 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-105),([5,5,2,1,1],105),([5,5,4],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x10922,node14864x10922,node8720x10922,by simp⟩

theorem node254480x174762 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (-756 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],252),([5,5,2,1,1,1,1],-224),([5,5,4,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x43690,node64016x43690,node57872x43690,by simp⟩

theorem node41488x43690 : directEndpoint [5,5,4,2] [2,2,2,2,2,2,2,2] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],140),([5,5,2,2],-210),([5,5,4],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x10922,node10768x10922,node8720x10922,by simp⟩

theorem node172560x174762 : directEndpoint [5,5,4,2,2] [2,2,2,2,2,2,2,2,2] = (-1890 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],560),([5,5,2,2,2],-630),([5,5,4,1,1],280),([5,5,4,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x43690,node43536x43690,node57872x43690,node41488x43690,by simp⟩

theorem node958992x699050 : directEndpoint [5,5,4,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (5670 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,1,1],-1512),([5,5,2,2,2,1,1],1512),([5,5,4,1,1,1,1],-756),([5,5,4,2,2],-1890)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239752x174762,node240144x174762,node254480x174762,node172560x174762,by simp⟩

theorem node139792x174762 : directEndpoint [5,5,4,4] [2,2,2,2,2,2,2,2,2] = (-1260 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],280),([5,5,3,3],560),([5,5,4,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x43690,node37392x43690,node41488x43690,by simp⟩

theorem node664080x699050 : directEndpoint [5,5,4,4,2] [2,2,2,2,2,2,2,2,2,2] = (-6300 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],1260),([5,5,3,3,2],1890),([5,5,4,2,2],-1890),([5,5,4,4],-1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x174762,node168464x174762,node172560x174762,node139792x174762,by simp⟩

theorem node3809808x2796202 : directEndpoint [5,5,4,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (20790 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],-3780),([5,5,3,3,2,1,1],-5040),([5,5,4,2,2,1,1],5670),([5,5,4,4,2],-6300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x699050,node954896x699050,node958992x699050,node664080x699050,by simp⟩

theorem node14912x10922 : directEndpoint [7,3,2,1,1] [2,2,2,2,2,2,2] = (35 : ℤ) := by
  decide +kernel

theorem node64064x43690 : directEndpoint [7,3,2,1,1,1,1] [2,2,2,2,2,2,2,2] = (-70 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1],-35),([7,3,2,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16016x10922,node14912x10922,by simp⟩

theorem node10816x10922 : directEndpoint [7,3,2,2] [2,2,2,2,2,2,2] = (-84 : ℤ) := by
  decide +kernel

theorem node43584x43690 : directEndpoint [7,3,2,2,2] [2,2,2,2,2,2,2,2] = (-224 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-105),([7,3,2,1,1],35),([7,3,2,2],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x10922,node14912x10922,node10816x10922,by simp⟩

theorem node240192x174762 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (504 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],210),([7,3,2,1,1,1,1],-70),([7,3,2,2,2],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x43690,node64064x43690,node43584x43690,by simp⟩

theorem node12864x10922 : directEndpoint [7,3,3,1] [2,2,2,2,2,2,2] = (63 : ℤ) := by
  decide +kernel

theorem node37440x43690 : directEndpoint [7,3,3,3] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],105),([7,3,2,2],-84),([7,3,3,1],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x10922,node10816x10922,node12864x10922,by simp⟩

theorem node168512x174762 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,2,2,2,2] = (756 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],280),([7,3,2,2,2],-224),([7,3,3,3],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43690,node43584x43690,node37440x43690,by simp⟩

theorem node954944x699050 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-1890 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],-630),([7,3,2,2,2,1,1],504),([7,3,3,3,2],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x174762,node240192x174762,node168512x174762,by simp⟩

theorem node10304x10922 : directEndpoint [7,5,2] [2,2,2,2,2,2,2] = (-70 : ℤ) := by
  decide +kernel

theorem node59456x43690 : directEndpoint [7,5,2,1,1] [2,2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],105),([7,3,2,1,1],35),([7,5,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x10922,node14912x10922,node10304x10922,by simp⟩

theorem node256064x174762 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (-504 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],-224),([7,3,2,1,1,1,1],-70),([7,5,2,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x43690,node64064x43690,node59456x43690,by simp⟩

theorem node14400x10922 : directEndpoint [7,5,1,1] [2,2,2,2,2,2,2] = (84 : ℤ) := by
  decide +kernel

theorem node43072x43690 : directEndpoint [7,5,2,2] [2,2,2,2,2,2,2,2] = (-448 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],-210),([7,3,2,2],-84),([7,5,1,1],84),([7,5,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x10922,node10816x10922,node14400x10922,node10304x10922,by simp⟩

theorem node174144x174762 : directEndpoint [7,5,2,2,2] [2,2,2,2,2,2,2,2,2] = (-1512 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-630),([7,3,2,2,2],-224),([7,5,2,1,1],210),([7,5,2,2],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x43690,node43584x43690,node59456x43690,node43072x43690,by simp⟩

theorem node960576x699050 : directEndpoint [7,5,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (4032 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1],1512),([7,3,2,2,2,1,1],504),([7,5,2,1,1,1,1],-504),([7,5,2,2,2],-1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240144x174762,node240192x174762,node256064x174762,node174144x174762,by simp⟩

theorem node51264x43690 : directEndpoint [7,5,3,1] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],105),([7,3,3,1],63),([7,5,1,1],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x10922,node12864x10922,node14400x10922,by simp⟩

theorem node149568x174762 : directEndpoint [7,5,3,3] [2,2,2,2,2,2,2,2,2] = (1512 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],560),([7,3,3,3],252),([7,5,2,2],-448),([7,5,3,1],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x43690,node37440x43690,node43072x43690,node51264x43690,by simp⟩

theorem node673856x699050 : directEndpoint [7,5,3,3,2] [2,2,2,2,2,2,2,2,2,2] = (5670 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2],1890),([7,3,3,3,2],756),([7,5,2,2,2],-1512),([7,5,3,3],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node168464x174762,node168512x174762,node174144x174762,node149568x174762,by simp⟩

theorem node3819584x2796202 : directEndpoint [7,5,3,3,2,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (-16632 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2,1,1],-5040),([7,3,3,3,2,1,1],-1890),([7,5,2,2,2,1,1],4032),([7,5,3,3,2],5670)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node954896x699050,node954944x699050,node960576x699050,node673856x699050,by simp⟩

theorem node34880x43690 : directEndpoint [7,5,4] [2,2,2,2,2,2,2,2] = (-140 : ℤ) := by
  decide +kernel

theorem node231488x174762 : directEndpoint [7,5,4,1,1] [2,2,2,2,2,2,2,2,2] = (630 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],280),([7,5,2,1,1],210),([7,5,4],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x43690,node59456x43690,node34880x43690,by simp⟩

theorem node1017920x699050 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (-1890 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-756),([7,5,2,1,1,1,1],-504),([7,5,4,1,1],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x174762,node256064x174762,node231488x174762,by simp⟩

theorem node165952x174762 : directEndpoint [7,5,4,2] [2,2,2,2,2,2,2,2,2] = (-1008 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],-420),([7,5,2,2],-448),([7,5,4],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x43690,node43072x43690,node34880x43690,by simp⟩

theorem node690240x699050 : directEndpoint [7,5,4,2,2] [2,2,2,2,2,2,2,2,2,2] = (-5040 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2],-1890),([7,5,2,2,2],-1512),([7,5,4,1,1],630),([7,5,4,2],-1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node172560x174762,node174144x174762,node231488x174762,node165952x174762,by simp⟩

theorem node3835968x2796202 : directEndpoint [7,5,4,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (16632 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2,1,1],5670),([7,5,2,2,2,1,1],4032),([7,5,4,1,1,1,1],-1890),([7,5,4,2,2],-5040)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node958992x699050,node960576x699050,node1017920x699050,node690240x699050,by simp⟩

theorem node559168x699050 : directEndpoint [7,5,4,4] [2,2,2,2,2,2,2,2,2,2] = (-3780 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],-1260),([7,5,3,3],1512),([7,5,4,2],-1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x174762,node149568x174762,node165952x174762,by simp⟩

theorem node2656320x2796202 : directEndpoint [7,5,4,4,2] [2,2,2,2,2,2,2,2,2,2,2] = (-20790 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],-6300),([7,5,3,3,2],5670),([7,5,4,2,2],-5040),([7,5,4,4],-3780)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x699050,node673856x699050,node690240x699050,node559168x699050,by simp⟩

theorem node15239232x11184810 : directEndpoint [7,5,4,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (74844 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,1,1],20790),([7,5,3,3,2,1,1],-16632),([7,5,4,2,2,1,1],16632),([7,5,4,4,2],-20790)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3809808x2796202,node3819584x2796202,node3835968x2796202,node2656320x2796202,by simp⟩

theorem pass11184810 : sourceCheck [2,2,2,2,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x11184810]
  decide +kernel

#print axioms pass11184810
end
end KiwiLean.S0047.FiniteAtlas24
