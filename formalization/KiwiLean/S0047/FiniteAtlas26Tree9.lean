import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree8

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node13652x10922 : directEndpoint [3,2,2,2,2,2,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node15652x10922 : directEndpoint [3,3,3,2,1,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node54564x43690 : directEndpoint [3,3,3,2,2,2,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],0),([3,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x10922,node15652x10922,by simp⟩

theorem node62600x43690 : directEndpoint [4,4,3,2,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node218248x174762 : directEndpoint [4,4,3,2,2,2,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],0),([4,4,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x43690,node62600x43690,by simp⟩

theorem node3924x2730 : directEndpoint [3,2,2,2,1,1,1] [2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node4048x2730 : directEndpoint [5,2,1,1,1,1,1] [2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node3408x2730 : directEndpoint [5,2,2,2,1] [2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node15696x10922 : directEndpoint [5,2,2,2,1,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1],0),([5,2,1,1,1,1,1],0),([5,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3924x2730,node4048x2730,node3408x2730,by simp⟩

theorem node54608x43690 : directEndpoint [5,2,2,2,2,2,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],0),([5,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x10922,node15696x10922,by simp⟩

theorem node13456x10922 : directEndpoint [5,3,3,2,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node62608x43690 : directEndpoint [5,3,3,2,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,1,1,1],0),([5,2,2,2,1,1,1],0),([5,3,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15652x10922,node15696x10922,node13456x10922,by simp⟩

theorem node218256x174762 : directEndpoint [5,3,3,2,2,2,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],0),([5,2,2,2,2,2,1],0),([5,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x43690,node54608x43690,node62608x43690,by simp⟩

theorem node53776x43690 : directEndpoint [5,5,3,2,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node250384x174762 : directEndpoint [5,5,3,2,1,1,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,1,1,1],0),([5,3,3,2,1,1,1],0),([5,5,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62600x43690,node62608x43690,node53776x43690,by simp⟩

theorem node872976x699050 : directEndpoint [5,5,3,2,2,2,1] [2,2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,2,1],0),([5,3,3,2,2,2,1],0),([5,5,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218248x174762,node218256x174762,node250384x174762,by simp⟩

theorem node10532x10922 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,2,2] = (70 : ℤ) := by
  decide +kernel

theorem node2724x2730 : directEndpoint [3,3,2,2,2] [2,2,2,2,2,2] = (-40 : ℤ) := by
  decide +kernel

theorem node2728x2730 : directEndpoint [4,2,2,2,2] [2,2,2,2,2,2] = (45 : ℤ) := by
  decide +kernel

theorem node3720x2730 : directEndpoint [4,4,2,1,1] [2,2,2,2,2,2] = (-45 : ℤ) := by
  decide +kernel

theorem node2696x2730 : directEndpoint [4,4,2,2] [2,2,2,2,2,2] = (80 : ℤ) := by
  decide +kernel

theorem node10888x10922 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-40),([4,2,2,2,2],45),([4,4,2,1,1],-45),([4,4,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x2730,node2728x2730,node3720x2730,node2696x2730,by simp⟩

theorem node9352x10922 : directEndpoint [4,4,3,3] [2,2,2,2,2,2,2] = (-140 : ℤ) := by
  decide +kernel

theorem node42120x43690 : directEndpoint [4,4,3,3,2] [2,2,2,2,2,2,2,2] = (-420 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],70),([4,4,2,2,2],210),([4,4,3,3],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x10922,node10888x10922,node9352x10922,by simp⟩

theorem node10824x10922 : directEndpoint [4,3,3,2,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem node14472x10922 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem node10376x10922 : directEndpoint [4,4,4,2] [2,2,2,2,2,2,2] = (140 : ℤ) := by
  decide +kernel

theorem node43144x43690 : directEndpoint [4,4,4,2,2] [2,2,2,2,2,2,2,2] = (560 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-105),([4,4,2,2,2],210),([4,4,4,1,1],-105),([4,4,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x10922,node10888x10922,node14472x10922,node10376x10922,by simp⟩

theorem node34952x43690 : directEndpoint [4,4,4,4] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-140),([4,4,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x10922,node10376x10922,by simp⟩

theorem node166024x174762 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,2,2,2,2] = (1260 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],-420),([4,4,4,2,2],560),([4,4,4,4],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x43690,node43144x43690,node34952x43690,by simp⟩

theorem node10896x10922 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem node9360x10922 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  decide +kernel

theorem node42128x43690 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],70),([5,3,2,2,2],-105),([5,3,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x10922,node10896x10922,node9360x10922,by simp⟩

theorem node14864x10922 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  decide +kernel

theorem node10768x10922 : directEndpoint [5,5,2,2] [2,2,2,2,2,2,2] = (-210 : ℤ) := by
  decide +kernel

theorem node43536x43690 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],210),([5,3,2,2,2],-105),([5,5,2,1,1],105),([5,5,2,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x10922,node10896x10922,node14864x10922,node10768x10922,by simp⟩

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

theorem node8720x10922 : directEndpoint [5,5,4] [2,2,2,2,2,2,2] = (-70 : ℤ) := by
  decide +kernel

theorem node57872x43690 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-105),([5,5,2,1,1],105),([5,5,4],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x10922,node14864x10922,node8720x10922,by simp⟩

theorem node41488x43690 : directEndpoint [5,5,4,2] [2,2,2,2,2,2,2,2] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],140),([5,5,2,2],-210),([5,5,4],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x10922,node10768x10922,node8720x10922,by simp⟩

theorem node172560x174762 : directEndpoint [5,5,4,2,2] [2,2,2,2,2,2,2,2,2] = (-1890 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],560),([5,5,2,2,2],-630),([5,5,4,1,1],280),([5,5,4,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x43690,node43536x43690,node57872x43690,node41488x43690,by simp⟩

theorem node139792x174762 : directEndpoint [5,5,4,4] [2,2,2,2,2,2,2,2,2] = (-1260 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],280),([5,5,3,3],560),([5,5,4,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x43690,node37392x43690,node41488x43690,by simp⟩

theorem node664080x699050 : directEndpoint [5,5,4,4,2] [2,2,2,2,2,2,2,2,2,2] = (-6300 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],1260),([5,5,3,3,2],1890),([5,5,4,2,2],-1890),([5,5,4,4],-1260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x174762,node168464x174762,node172560x174762,node139792x174762,by simp⟩

theorem node6955536x5592404 : directEndpoint [5,5,4,4,2,2,1] [3,2,2,2,2,2,2,2,2,2,2] = (6300 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],0),([5,5,4,4,2],-6300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x699050,node664080x699050,by simp⟩

theorem node16192x10922 : directEndpoint [7,2,1,1,1,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node13632x10922 : directEndpoint [7,2,2,2,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node62784x43690 : directEndpoint [7,2,2,2,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],0),([7,2,1,1,1,1,1],0),([7,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x10922,node16192x10922,node13632x10922,by simp⟩

theorem node218432x174762 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],0),([7,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x43690,node62784x43690,by simp⟩

theorem node53824x43690 : directEndpoint [7,3,3,2,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node250432x174762 : directEndpoint [7,3,3,2,1,1,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],0),([7,2,2,2,1,1,1],0),([7,3,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x43690,node62784x43690,node53824x43690,by simp⟩

theorem node873024x699050 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],0),([7,2,2,2,2,2,1],0),([7,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x174762,node218432x174762,node250432x174762,by simp⟩

theorem node16144x10922 : directEndpoint [5,4,1,1,1,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node14608x10922 : directEndpoint [5,4,3,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node63760x43690 : directEndpoint [5,4,3,1,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([5,4,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x10922,node14608x10922,by simp⟩

theorem node15424x10922 : directEndpoint [7,4,1,1,1] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node64576x43690 : directEndpoint [7,4,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([7,2,1,1,1,1,1],0),([7,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x10922,node16192x10922,node15424x10922,by simp⟩

theorem node9280x10922 : directEndpoint [7,4,3] [2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node58432x43690 : directEndpoint [7,4,3,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1],0),([7,4,1,1,1],0),([7,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14608x10922,node15424x10922,node9280x10922,by simp⟩

theorem node255040x174762 : directEndpoint [7,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],0),([7,4,1,1,1,1,1],0),([7,4,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x43690,node64576x43690,node58432x43690,by simp⟩

theorem node61504x43690 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node258112x174762 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],0),([7,6,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x43690,node61504x43690,by simp⟩

theorem node36928x43690 : directEndpoint [7,6,3] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node233536x174762 : directEndpoint [7,6,3,1,1] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1],0),([7,6,1,1,1],0),([7,6,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58432x43690,node61504x43690,node36928x43690,by simp⟩

theorem node1019968x699050 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],0),([7,6,1,1,1,1,1],0),([7,6,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x174762,node258112x174762,node233536x174762,by simp⟩

theorem node43280x43690 : directEndpoint [5,4,3,2,2] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node42048x43690 : directEndpoint [7,4,3,2] [2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node173120x174762 : directEndpoint [7,4,3,2,2] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,2,2],0),([7,4,3,1,1],0),([7,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43280x43690,node58432x43690,node42048x43690,by simp⟩

theorem node168000x174762 : directEndpoint [7,6,3,2] [2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  decide +kernel

theorem node692288x699050 : directEndpoint [7,6,3,2,2] [2,2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2],0),([7,6,3,1,1],0),([7,6,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173120x174762,node233536x174762,node168000x174762,by simp⟩

theorem node6983744x5592404 : directEndpoint [7,6,3,2,2,2,1] [3,2,2,2,2,2,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],0),([7,3,3,2,2,2,1],0),([7,6,3,1,1,1,1],0),([7,6,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x699050,node873024x699050,node1019968x699050,node692288x699050,by simp⟩

theorem node5312576x5592404 : directEndpoint [7,6,4,4,2] [3,2,2,2,2,2,2,2,2,2,2] = (6300 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],-6300),([7,6,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x699050,node692288x699050,by simp⟩

theorem node55644224x44739236 : directEndpoint [7,6,4,4,2,2,1] [3,3,2,2,2,2,2,2,2,2,2,2] = (-12600 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],6300),([7,6,3,2,2,2,1],0),([7,6,4,4,2],6300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x5592404,node6983744x5592404,node5312576x5592404,by simp⟩

theorem pass44739236 : sourceCheck [3,3,2,2,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x44739236]
  decide +kernel

theorem node109128x131066 : directEndpoint [4,3,3,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (28314 : ℤ) := by
  decide +kernel

theorem node31880x32766 : directEndpoint [4,4,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11154 : ℤ) := by
  decide +kernel

theorem node31888x32766 : directEndpoint [5,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12870 : ℤ) := by
  decide +kernel

theorem node32272x32766 : directEndpoint [5,5,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1638 : ℤ) := by
  decide +kernel

theorem node29200x32766 : directEndpoint [5,5,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6006 : ℤ) := by
  decide +kernel

theorem node127504x131066 : directEndpoint [5,5,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-9360 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],-11154),([5,3,3,1,1,1,1],-12870),([5,5,1,1,1,1,1],-1638),([5,5,3,1,1],6006)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32766,node31888x32766,node32272x32766,node29200x32766,by simp⟩

theorem node21640x32766 : directEndpoint [4,4,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6435 : ℤ) := by
  decide +kernel

theorem node21648x32766 : directEndpoint [5,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6006 : ℤ) := by
  decide +kernel

theorem node21008x32766 : directEndpoint [5,5,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6435 : ℤ) := by
  decide +kernel

theorem node86544x131066 : directEndpoint [5,5,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (858 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],-6435),([5,3,3,2,2],-6006),([5,5,3,1,1],6006),([5,5,3,2],6435)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x32766,node21648x32766,node29200x32766,node21008x32766,by simp⟩

theorem node872976x1048532 : directEndpoint [5,5,3,2,2,2,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-38532 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],28314),([5,5,3,1,1,1,1],-9360),([5,5,3,2,2],858)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131066,node127504x131066,node86544x131066,by simp⟩

theorem node664080x1048532 : directEndpoint [5,5,4,4,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-858 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],858)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x131066,by simp⟩

theorem node6955536x8388260 : directEndpoint [5,5,4,4,2,2,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (39390 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],-38532),([5,5,4,4,2],-858)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1048532,node664080x1048532,by simp⟩

theorem node32064x32766 : directEndpoint [7,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-495 : ℤ) := by
  decide +kernel

theorem node32320x32766 : directEndpoint [7,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (495 : ℤ) := by
  decide +kernel

theorem node29248x32766 : directEndpoint [7,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12870 : ℤ) := by
  decide +kernel

theorem node127552x131066 : directEndpoint [7,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-24750 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-12870),([7,2,2,1,1,1,1],-495),([7,3,1,1,1,1,1],495),([7,3,3,1,1],12870)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32766,node32064x32766,node32320x32766,node29248x32766,by simp⟩

theorem node21824x32766 : directEndpoint [7,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1638 : ℤ) := by
  decide +kernel

theorem node21056x32766 : directEndpoint [7,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11154 : ℤ) := by
  decide +kernel

theorem node86592x131066 : directEndpoint [7,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-9360 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-6006),([7,2,2,2,2],1638),([7,3,3,1,1],12870),([7,3,3,2],11154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32766,node21824x32766,node29248x32766,node21056x32766,by simp⟩

theorem node873024x1048532 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12924 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],28314),([7,3,3,1,1,1,1],-24750),([7,3,3,2,2],-9360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131066,node127552x131066,node86592x131066,by simp⟩

theorem node102464x131066 : directEndpoint [7,6,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (28314 : ℤ) := by
  decide +kernel

theorem node1019968x1048532 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12924 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-9360),([7,3,3,1,1,1,1],-24750),([7,6,3,1],28314)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x131066,node127552x131066,node102464x131066,by simp⟩

theorem node692288x1048532 : directEndpoint [7,6,3,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-38532 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],858),([7,3,3,2,2],-9360),([7,6,3,1],28314)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x131066,node86592x131066,node102464x131066,by simp⟩

theorem node6983744x8388260 : directEndpoint [7,6,3,2,2,2,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (102912 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],-38532),([7,3,3,2,2,2,1],12924),([7,6,3,1,1,1,1],12924),([7,6,3,2,2],-38532)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1048532,node873024x1048532,node1019968x1048532,node692288x1048532,by simp⟩

theorem node5312576x8388260 : directEndpoint [7,6,4,4,2] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (39390 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],-858),([7,6,3,2,2],-38532)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1048532,node692288x1048532,by simp⟩

theorem node55644224x67106084 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-181692 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],39390),([7,6,3,2,2,2,1],102912),([7,6,4,4,2],39390)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8388260,node6983744x8388260,node5312576x8388260,by simp⟩

theorem pass67106084 : sourceCheck [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67106084]
  decide +kernel

theorem node6826x8186 : directEndpoint [2,2,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (69 : ℤ) := by
  decide +kernel

theorem node1962x2046 : directEndpoint [2,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-69 : ℤ) := by
  decide +kernel

theorem node2024x2046 : directEndpoint [4,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-162 : ℤ) := by
  decide +kernel

theorem node1704x2046 : directEndpoint [4,2,2,2,1] [2,1,1,1,1,1,1,1,1,1] = (-147 : ℤ) := by
  decide +kernel

theorem node7848x8186 : directEndpoint [4,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],-69),([4,2,1,1,1,1,1],-162),([4,2,2,2,1],-147)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x2046,node2024x2046,node1704x2046,by simp⟩

theorem node27304x32746 : directEndpoint [4,2,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-171 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],69),([4,2,2,2,1,1,1],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8186,node7848x8186,by simp⟩

theorem node6728x8186 : directEndpoint [4,3,3,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (147 : ℤ) := by
  decide +kernel

theorem node31304x32746 : directEndpoint [4,3,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-387 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1],240),([4,3,3,2,1],147)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7848x8186,node6728x8186,by simp⟩

theorem node109128x130986 : directEndpoint [4,3,3,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (558 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-171),([4,3,3,2,1,1,1],-387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x32746,node31304x32746,by simp⟩

theorem node2004x2046 : directEndpoint [3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  decide +kernel

theorem node2020x2046 : directEndpoint [3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-119 : ℤ) := by
  decide +kernel

theorem node1828x2046 : directEndpoint [3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem node7972x8186 : directEndpoint [3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (155 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-190),([3,3,1,1,1,1,1],-119),([3,3,3,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2046,node2020x2046,node1828x2046,by simp⟩

theorem node1928x2046 : directEndpoint [4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x8186 : directEndpoint [4,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-119),([4,2,1,1,1,1,1],-162),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2046,node2024x2046,node1928x2046,by simp⟩

theorem node7304x8186 : directEndpoint [4,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem node31880x32746 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],155),([4,4,1,1,1,1,1],-28),([4,4,3,1,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8186,node8072x8186,node7304x8186,by simp⟩

theorem node2032x2046 : directEndpoint [5,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node1872x2046 : directEndpoint [5,2,2,1,1] [2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem node8016x8186 : directEndpoint [5,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-190),([5,1,1,1,1,1,1],-42),([5,2,2,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2046,node2032x2046,node1872x2046,by simp⟩

theorem node1936x2046 : directEndpoint [5,3,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node8080x8186 : directEndpoint [5,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-119),([5,1,1,1,1,1,1],-42),([5,3,1,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2046,node2032x2046,node1936x2046,by simp⟩

theorem node7312x8186 : directEndpoint [5,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  decide +kernel

theorem node31888x32746 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],155),([5,2,2,1,1,1,1],-120),([5,3,1,1,1,1,1],-189),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8186,node8016x8186,node8080x8186,node7312x8186,by simp⟩

theorem node7696x8186 : directEndpoint [5,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node32272x32746 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],-28),([5,3,1,1,1,1,1],-189),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8186,node8080x8186,node7696x8186,by simp⟩

theorem node4624x8186 : directEndpoint [5,5,3] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem node29200x32746 : directEndpoint [5,5,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],27),([5,3,3,1,1],-112),([5,5,1,1,1],-35),([5,5,3],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x8186,node7312x8186,node7696x8186,node4624x8186,by simp⟩

theorem node127504x130986 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],-210),([5,3,3,1,1,1,1],198),([5,5,1,1,1,1,1],-126),([5,5,3,1,1],-294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32746,node31888x32746,node32272x32746,node29200x32746,by simp⟩

theorem node5412x8186 : directEndpoint [3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem node5256x8186 : directEndpoint [4,4,3,2] [2,2,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node21640x32746 : directEndpoint [4,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],120),([4,4,3,1,1],27),([4,4,3,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8186,node7304x8186,node5256x8186,by simp⟩

theorem node5456x8186 : directEndpoint [5,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node5264x8186 : directEndpoint [5,3,3,2] [2,2,1,1,1,1,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem node21648x32746 : directEndpoint [5,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (294 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],120),([5,2,2,2,2],-35),([5,3,3,1,1],-112),([5,3,3,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8186,node5456x8186,node7312x8186,node5264x8186,by simp⟩

theorem node21008x32746 : directEndpoint [5,5,3,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem node86544x130986 : directEndpoint [5,5,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (714 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],-63),([5,3,3,2,2],294),([5,5,3,1,1],-294),([5,5,3,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x32746,node21648x32746,node29200x32746,node21008x32746,by simp⟩

theorem node872976x1047892 : directEndpoint [5,5,3,2,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-696 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],558),([5,5,3,1,1,1,1],576),([5,5,3,2,2],714)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x130986,node127504x130986,node86544x130986,by simp⟩

theorem node664080x1047892 : directEndpoint [5,5,4,4,2] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-714 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],714)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x130986,by simp⟩

theorem node6955536x8383140 : directEndpoint [5,5,4,4,2,2,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1410 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],-696),([5,5,4,4,2],-714)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1047892,node664080x1047892,by simp⟩

theorem node8128x8186 : directEndpoint [7,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem node7488x8186 : directEndpoint [7,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  decide +kernel

theorem node32064x32746 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (153 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-120),([7,1,1,1,1,1,1],-84),([7,2,2,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8186,node8128x8186,node7488x8186,by simp⟩

theorem node7744x8186 : directEndpoint [7,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  decide +kernel

theorem node32320x32746 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-153 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],-189),([7,1,1,1,1,1,1],-84),([7,3,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8186,node8128x8186,node7744x8186,by simp⟩

theorem node4672x8186 : directEndpoint [7,3,3] [2,2,1,1,1,1,1,1,1,1,1] = (155 : ℤ) := by
  decide +kernel

theorem node29248x32746 : directEndpoint [7,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-198 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([7,2,2,1,1],-189),([7,3,1,1,1],-120),([7,3,3],155)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7488x8186,node7744x8186,node4672x8186,by simp⟩

theorem node127552x130986 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],198),([7,2,2,1,1,1,1],153),([7,3,1,1,1,1,1],-153),([7,3,3,1,1],-198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32746,node32064x32746,node32320x32746,node29248x32746,by simp⟩

theorem node5440x8186 : directEndpoint [7,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem node21824x32746 : directEndpoint [7,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([7,2,2,1,1],-189),([7,2,2,2],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7488x8186,node5440x8186,by simp⟩

theorem node21056x32746 : directEndpoint [7,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],27),([7,2,2,2],-28),([7,3,3],155)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8186,node5440x8186,node4672x8186,by simp⟩

theorem node86592x130986 : directEndpoint [7,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],294),([7,2,2,2,2],126),([7,3,3,1,1],-198),([7,3,3,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32746,node21824x32746,node29248x32746,node21056x32746,by simp⟩

theorem node873024x1047892 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],558),([7,3,3,1,1,1,1],90),([7,3,3,2,2],576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x130986,node127552x130986,node86592x130986,by simp⟩

theorem node102464x130986 : directEndpoint [7,6,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (558 : ℤ) := by
  decide +kernel

theorem node1019968x1047892 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],576),([7,3,3,1,1,1,1],90),([7,6,3,1],558)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x130986,node127552x130986,node102464x130986,by simp⟩

theorem node692288x1047892 : directEndpoint [7,6,3,2,2] [3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-696 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],714),([7,3,3,2,2],576),([7,6,3,1],558)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x130986,node86592x130986,node102464x130986,by simp⟩

theorem node6983744x8383140 : directEndpoint [7,6,3,2,2,2,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1536 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],-696),([7,3,3,2,2,2,1],72),([7,6,3,1,1,1,1],72),([7,6,3,2,2],-696)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1047892,node873024x1047892,node1019968x1047892,node692288x1047892,by simp⟩

theorem node5312576x8383140 : directEndpoint [7,6,4,4,2] [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1410 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],-714),([7,6,3,2,2],-696)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1047892,node692288x1047892,by simp⟩

theorem node55644224x67065124 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-4356 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],1410),([7,6,3,2,2,2,1],1536),([7,6,4,4,2],1410)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8383140,node6983744x8383140,node5312576x8383140,by simp⟩

theorem pass67065124 : sourceCheck [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67065124]
  decide +kernel

theorem node6826x8106 : directEndpoint [2,2,2,2,2,2,1] [2,2,2,2,1,1,1,1,1] = (13 : ℤ) := by
  decide +kernel

theorem node1962x2026 : directEndpoint [2,2,2,2,1,1,1] [2,2,2,1,1,1,1,1] = (-13 : ℤ) := by
  decide +kernel

theorem node2024x2026 : directEndpoint [4,2,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (18 : ℤ) := by
  decide +kernel

theorem node1704x2026 : directEndpoint [4,2,2,2,1] [2,2,2,1,1,1,1,1] = (17 : ℤ) := by
  decide +kernel

theorem node7848x8106 : directEndpoint [4,2,2,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],-13),([4,2,1,1,1,1,1],18),([4,2,2,2,1],17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x2026,node2024x2026,node1704x2026,by simp⟩

theorem node27304x32426 : directEndpoint [4,2,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (61 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],13),([4,2,2,2,1,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8106,node7848x8106,by simp⟩

theorem node6728x8106 : directEndpoint [4,3,3,2,1] [2,2,2,2,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem node31304x32426 : directEndpoint [4,3,3,2,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (65 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1],-48),([4,3,3,2,1],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7848x8106,node6728x8106,by simp⟩

theorem node109128x129706 : directEndpoint [4,3,3,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],61),([4,3,3,2,1,1,1],65)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x32426,node31304x32426,by simp⟩

theorem node2004x2026 : directEndpoint [3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node2020x2026 : directEndpoint [3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node1828x2026 : directEndpoint [3,3,3,1,1] [2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  decide +kernel

theorem node7972x8106 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-10),([3,3,1,1,1,1,1],-3),([3,3,3,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2026,node2020x2026,node1828x2026,by simp⟩

theorem node1928x2026 : directEndpoint [4,4,1,1,1] [2,2,2,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x8106 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-3),([4,2,1,1,1,1,1],18),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2026,node2024x2026,node1928x2026,by simp⟩

theorem node7304x8106 : directEndpoint [4,4,3,1,1] [2,2,2,2,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node31880x32426 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([4,4,1,1,1,1,1],36),([4,4,3,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8106,node8072x8106,node7304x8106,by simp⟩

theorem node2032x2026 : directEndpoint [5,1,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node1872x2026 : directEndpoint [5,2,2,1,1] [2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node8016x8106 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-10),([5,1,1,1,1,1,1],14),([5,2,2,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2026,node2032x2026,node1872x2026,by simp⟩

theorem node1936x2026 : directEndpoint [5,3,1,1,1] [2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem node8080x8106 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (27 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-3),([5,1,1,1,1,1,1],14),([5,3,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2026,node2032x2026,node1936x2026,by simp⟩

theorem node7312x8106 : directEndpoint [5,3,3,1,1] [2,2,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem node31888x32426 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (130 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([5,2,2,1,1,1,1],-40),([5,3,1,1,1,1,1],27),([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8106,node8016x8106,node8080x8106,node7312x8106,by simp⟩

theorem node7696x8106 : directEndpoint [5,5,1,1,1] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node32272x32426 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],36),([5,3,1,1,1,1,1],27),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8106,node8080x8106,node7696x8106,by simp⟩

theorem node4624x8106 : directEndpoint [5,5,3] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node29200x32426 : directEndpoint [5,5,3,1,1] [2,2,2,2,2,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],-9),([5,3,3,1,1],-48),([5,5,1,1,1],-3),([5,5,3],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x8106,node7312x8106,node7696x8106,node4624x8106,by simp⟩

theorem node127504x129706 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],30),([5,3,3,1,1,1,1],130),([5,5,1,1,1,1,1],-6),([5,5,3,1,1],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32426,node31888x32426,node32272x32426,node29200x32426,by simp⟩

theorem node5412x8106 : directEndpoint [3,3,3,2,2] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node5256x8106 : directEndpoint [4,4,3,2] [2,2,2,2,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem node21640x32426 : directEndpoint [4,4,3,2,2] [2,2,2,2,2,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],8),([4,4,3,1,1],-9),([4,4,3,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8106,node7304x8106,node5256x8106,by simp⟩

theorem node5456x8106 : directEndpoint [5,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node5264x8106 : directEndpoint [5,3,3,2] [2,2,2,2,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node21648x32426 : directEndpoint [5,3,3,2,2] [2,2,2,2,2,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],8),([5,2,2,2,2],-3),([5,3,3,1,1],-48),([5,3,3,2],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8106,node5456x8106,node7312x8106,node5264x8106,by simp⟩

theorem node21008x32426 : directEndpoint [5,5,3,2] [2,2,2,2,2,1,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node86544x129706 : directEndpoint [5,5,3,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],5),([5,3,3,2,2],50),([5,5,3,1,1],-50),([5,5,3,2],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x32426,node21648x32426,node29200x32426,node21008x32426,by simp⟩

theorem node872976x1037652 : directEndpoint [5,5,3,2,2,2,1] [3,2,2,2,2,2,2,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-126),([5,5,3,1,1,1,1],144),([5,5,3,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x129706,node127504x129706,node86544x129706,by simp⟩

theorem node664080x1037652 : directEndpoint [5,5,4,4,2] [3,2,2,2,2,2,2,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x129706,by simp⟩

theorem node6955536x8301220 : directEndpoint [5,5,4,4,2,2,1] [3,3,2,2,2,2,2,2,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],180),([5,5,4,4,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1037652,node664080x1037652,by simp⟩

theorem node8128x8106 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node7488x8106 : directEndpoint [7,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem node32064x32426 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-95 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-40),([7,1,1,1,1,1,1],28),([7,2,2,1,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8106,node8128x8106,node7488x8106,by simp⟩

theorem node7744x8106 : directEndpoint [7,3,1,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem node32320x32426 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (95 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],27),([7,1,1,1,1,1,1],28),([7,3,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8106,node8128x8106,node7744x8106,by simp⟩

theorem node4672x8106 : directEndpoint [7,3,3] [2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node29248x32426 : directEndpoint [7,3,3,1,1] [2,2,2,2,2,1,1,1,1,1] = (-130 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48),([7,2,2,1,1],27),([7,3,1,1,1],-40),([7,3,3],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,node7488x8106,node7744x8106,node4672x8106,by simp⟩

theorem node127552x129706 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (450 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],130),([7,2,2,1,1,1,1],-95),([7,3,1,1,1,1,1],95),([7,3,3,1,1],-130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32426,node32064x32426,node32320x32426,node29248x32426,by simp⟩

theorem node5440x8106 : directEndpoint [7,2,2,2] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem node21824x32426 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([7,2,2,1,1],27),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8106,node7488x8106,node5440x8106,by simp⟩

theorem node21056x32426 : directEndpoint [7,3,3,2] [2,2,2,2,2,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-9),([7,2,2,2],36),([7,3,3],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8106,node5440x8106,node4672x8106,by simp⟩

theorem node86592x129706 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],50),([7,2,2,2,2],6),([7,3,3,1,1],-130),([7,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32426,node21824x32426,node29248x32426,node21056x32426,by simp⟩

theorem node873024x1037652 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,2,2,2,2,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-126),([7,3,3,1,1,1,1],450),([7,3,3,2,2],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x129706,node127552x129706,node86592x129706,by simp⟩

theorem node102464x129706 : directEndpoint [7,6,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (-126 : ℤ) := by
  decide +kernel

theorem node1019968x1037652 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,2,2,2,2,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],144),([7,3,3,1,1,1,1],450),([7,6,3,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x129706,node127552x129706,node102464x129706,by simp⟩

theorem node692288x1037652 : directEndpoint [7,6,3,2,2] [3,2,2,2,2,2,2,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],90),([7,3,3,2,2],144),([7,6,3,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x129706,node86592x129706,node102464x129706,by simp⟩

theorem node6983744x8301220 : directEndpoint [7,6,3,2,2,2,1] [3,3,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],180),([7,3,3,2,2,2,1],180),([7,6,3,1,1,1,1],180),([7,6,3,2,2],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1037652,node873024x1037652,node1019968x1037652,node692288x1037652,by simp⟩

theorem node5312576x8301220 : directEndpoint [7,6,4,4,2] [3,3,2,2,2,2,2,2,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],-90),([7,6,3,2,2],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1037652,node692288x1037652,by simp⟩

theorem node55644224x66409764 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,2,2,2,2,2,2,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-90),([7,6,3,2,2,2,1],0),([7,6,4,4,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8301220,node6983744x8301220,node5312576x8301220,by simp⟩

theorem pass66409764 : sourceCheck [3,3,3,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66409764]
  decide +kernel

#print axioms pass66409764
end
end KiwiLean.S0047.FiniteAtlas26
