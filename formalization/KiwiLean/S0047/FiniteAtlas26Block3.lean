import KiwiLean.S0047.FiniteAtlas26Tree10
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem fact3x41024x64170 : directEndpoint [7,7,2] [2,2,2,2,2,2,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x41088x64170 : directEndpoint [8,6,2] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact3x32896x64170 : directEndpoint [8,8] [2,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact3x163968x256682 : directEndpoint [8,8,2] [2,2,2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([7,7,2],30),([8,6,2],48),([8,8],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x64170,fact3x41088x64170,fact3x32896x64170,by simp⟩

theorem fact3x41472x64170 : directEndpoint [10,4,2] [2,2,2,2,2,2,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact3x33280x64170 : directEndpoint [10,6] [2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact3x164352x256682 : directEndpoint [10,6,2] [2,2,2,2,2,2,2,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([8,6,2],48),([10,4,2],60),([10,6],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41088x64170,fact3x41472x64170,fact3x33280x64170,by simp⟩

theorem fact3x131584x256682 : directEndpoint [10,8] [2,2,2,2,2,2,2,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact3x655872x1026730 : directEndpoint [10,8,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([8,8,2],28),([10,6,2],140),([10,8],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x256682,fact3x164352x256682,fact3x131584x256682,by simp⟩

theorem fact3x43008x64170 : directEndpoint [12,2,2] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x34816x64170 : directEndpoint [12,4] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x165888x256682 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([10,4,2],60),([12,2,2],24),([12,4],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41472x64170,fact3x43008x64170,fact3x34816x64170,by simp⟩

theorem fact3x133120x256682 : directEndpoint [12,6] [2,2,2,2,2,2,2,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x657408x1026730 : directEndpoint [12,6,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (304 : ℤ) := by
  refine certified_endpoint [([10,6,2],140),([12,4,2],108),([12,6],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164352x256682,fact3x165888x256682,fact3x133120x256682,by simp⟩

theorem fact3x526336x1026730 : directEndpoint [12,8] [2,2,2,2,2,2,2,2,1,1,1,1] = (98 : ℤ) := by
  decide +kernel

theorem fact3x2623488x4106922 : directEndpoint [12,8,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (612 : ℤ) := by
  refine certified_endpoint [([10,8,2],210),([12,6,2],304),([12,8],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655872x1026730,fact3x657408x1026730,fact3x526336x1026730,by simp⟩

theorem fact3x172032x256682 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact3x139264x256682 : directEndpoint [14,4] [2,2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact3x663552x1026730 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (175 : ℤ) := by
  refine certified_endpoint [([12,4,2],108),([14,2,2],35),([14,4],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x165888x256682,fact3x172032x256682,fact3x139264x256682,by simp⟩

theorem fact3x532480x1026730 : directEndpoint [14,6] [2,2,2,2,2,2,2,2,1,1,1,1] = (88 : ℤ) := by
  decide +kernel

theorem fact3x2629632x4106922 : directEndpoint [14,6,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (567 : ℤ) := by
  refine certified_endpoint [([12,6,2],304),([14,4,2],175),([14,6],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x657408x1026730,fact3x663552x1026730,fact3x532480x1026730,by simp⟩

theorem fact3x2105344x4106922 : directEndpoint [14,8] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (186 : ℤ) := by
  refine certified_endpoint [([12,8],98),([14,6],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x526336x1026730,fact3x532480x1026730,by simp⟩

theorem fact3x10493952x16427690 : directEndpoint [14,8,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (1365 : ℤ) := by
  refine certified_endpoint [([12,8,2],612),([14,6,2],567),([14,8],186)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2623488x4106922,fact3x2629632x4106922,fact3x2105344x4106922,by simp⟩

theorem fact3x688128x1026730 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact3x557056x1026730 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (41 : ℤ) := by
  decide +kernel

theorem fact3x2654208x4106922 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (264 : ℤ) := by
  refine certified_endpoint [([14,4,2],175),([16,2,2],48),([16,4],41)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x663552x1026730,fact3x688128x1026730,fact3x557056x1026730,by simp⟩

theorem fact3x2129920x4106922 : directEndpoint [16,6] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (129 : ℤ) := by
  decide +kernel

theorem fact3x10518528x16427690 : directEndpoint [16,6,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([14,6,2],567),([16,4,2],264),([16,6],129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2629632x4106922,fact3x2654208x4106922,fact3x2129920x4106922,by simp⟩

theorem fact3x8421376x16427690 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (315 : ℤ) := by
  refine certified_endpoint [([14,8],186),([16,6],129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2105344x4106922,fact3x2129920x4106922,by simp⟩

theorem fact3x41975808x65710762 : directEndpoint [16,8,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (2640 : ℤ) := by
  refine certified_endpoint [([14,8,2],1365),([16,6,2],960),([16,8],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10493952x16427690,fact3x10518528x16427690,fact3x8421376x16427690,by simp⟩

theorem fact3x41024x65194 : directEndpoint [7,7,2] [2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact3x41088x65194 : directEndpoint [8,6,2] [2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x32896x65194 : directEndpoint [8,8] [2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x163968x260778 : directEndpoint [8,8,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([7,7,2],40),([8,6,2],120),([8,8],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x65194,fact3x41088x65194,fact3x32896x65194,by simp⟩

theorem fact3x41472x65194 : directEndpoint [10,4,2] [2,2,2,2,2,1,1,1,1,1,1] = (110 : ℤ) := by
  decide +kernel

theorem fact3x33280x65194 : directEndpoint [10,6] [2,2,2,2,2,1,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact3x164352x260778 : directEndpoint [10,6,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([8,6,2],120),([10,4,2],110),([10,6],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41088x65194,fact3x41472x65194,fact3x33280x65194,by simp⟩

theorem fact3x131584x260778 : directEndpoint [10,8] [2,2,2,2,2,2,1,1,1,1,1,1] = (90 : ℤ) := by
  decide +kernel

theorem fact3x655872x1043114 : directEndpoint [10,8,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (490 : ℤ) := by
  refine certified_endpoint [([8,8,2],100),([10,6,2],300),([10,8],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x260778,fact3x164352x260778,fact3x131584x260778,by simp⟩

theorem fact3x43008x65194 : directEndpoint [12,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x34816x65194 : directEndpoint [12,4] [2,2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact3x165888x260778 : directEndpoint [12,4,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([10,4,2],110),([12,2,2],20),([12,4],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41472x65194,fact3x43008x65194,fact3x34816x65194,by simp⟩

theorem fact3x133120x260778 : directEndpoint [12,6] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x657408x1043114 : directEndpoint [12,6,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (600 : ℤ) := by
  refine certified_endpoint [([10,6,2],300),([12,4,2],180),([12,6],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164352x260778,fact3x165888x260778,fact3x133120x260778,by simp⟩

theorem fact3x526336x1043114 : directEndpoint [12,8] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (210 : ℤ) := by
  decide +kernel

theorem fact3x2623488x4172458 : directEndpoint [12,8,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1300 : ℤ) := by
  refine certified_endpoint [([10,8,2],490),([12,6,2],600),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655872x1043114,fact3x657408x1043114,fact3x526336x1043114,by simp⟩

theorem fact3x172032x260778 : directEndpoint [14,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem fact3x139264x260778 : directEndpoint [14,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact3x663552x1043114 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (273 : ℤ) := by
  refine certified_endpoint [([12,4,2],180),([14,2,2],29),([14,4],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x165888x260778,fact3x172032x260778,fact3x139264x260778,by simp⟩

theorem fact3x532480x1043114 : directEndpoint [14,6] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (184 : ℤ) := by
  decide +kernel

theorem fact3x2629632x4172458 : directEndpoint [14,6,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1057 : ℤ) := by
  refine certified_endpoint [([12,6,2],600),([14,4,2],273),([14,6],184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x657408x1043114,fact3x663552x1043114,fact3x532480x1043114,by simp⟩

theorem fact3x2105344x4172458 : directEndpoint [14,8] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (394 : ℤ) := by
  refine certified_endpoint [([12,8],210),([14,6],184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x526336x1043114,fact3x532480x1043114,by simp⟩

theorem fact3x10493952x16689834 : directEndpoint [14,8,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (2751 : ℤ) := by
  refine certified_endpoint [([12,8,2],1300),([14,6,2],1057),([14,8],394)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2623488x4172458,fact3x2629632x4172458,fact3x2105344x4172458,by simp⟩

theorem fact3x688128x1043114 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact3x557056x1043114 : directEndpoint [16,4] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (79 : ℤ) := by
  decide +kernel

theorem fact3x2654208x4172458 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([14,4,2],273),([16,2,2],40),([16,4],79)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x663552x1043114,fact3x688128x1043114,fact3x557056x1043114,by simp⟩

theorem fact3x2129920x4172458 : directEndpoint [16,6] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (263 : ℤ) := by
  decide +kernel

theorem fact3x10518528x16689834 : directEndpoint [16,6,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1712 : ℤ) := by
  refine certified_endpoint [([14,6,2],1057),([16,4,2],392),([16,6],263)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2629632x4172458,fact3x2654208x4172458,fact3x2129920x4172458,by simp⟩

theorem fact3x8421376x16689834 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (657 : ℤ) := by
  refine certified_endpoint [([14,8],394),([16,6],263)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2105344x4172458,fact3x2129920x4172458,by simp⟩

theorem fact3x41975808x66759338 : directEndpoint [16,8,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (5120 : ℤ) := by
  refine certified_endpoint [([14,8,2],2751),([16,6,2],1712),([16,8],657)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10493952x16689834,fact3x10518528x16689834,fact3x8421376x16689834,by simp⟩

theorem fact3x41024x60074 : directEndpoint [7,7,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x41088x60074 : directEndpoint [8,6,2] [2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x32896x60074 : directEndpoint [8,8] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x163968x240298 : directEndpoint [8,8,2] [2,2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([7,7,2],0),([8,6,2],56),([8,8],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x60074,fact3x41088x60074,fact3x32896x60074,by simp⟩

theorem fact3x41472x60074 : directEndpoint [10,4,2] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact3x33280x60074 : directEndpoint [10,6] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x164352x240298 : directEndpoint [10,6,2] [2,2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([8,6,2],56),([10,4,2],70),([10,6],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41088x60074,fact3x41472x60074,fact3x33280x60074,by simp⟩

theorem fact3x131584x240298 : directEndpoint [10,8] [2,2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x655872x961194 : directEndpoint [10,8,2] [2,2,2,2,2,2,2,2,2,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([8,8,2],56),([10,6,2],140),([10,8],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x240298,fact3x164352x240298,fact3x131584x240298,by simp⟩

theorem fact3x43008x60074 : directEndpoint [12,2,2] [2,2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x34816x60074 : directEndpoint [12,4] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x165888x240298 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,2,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([10,4,2],70),([12,2,2],36),([12,4],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41472x60074,fact3x43008x60074,fact3x34816x60074,by simp⟩

theorem fact3x133120x240298 : directEndpoint [12,6] [2,2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact3x657408x961194 : directEndpoint [12,6,2] [2,2,2,2,2,2,2,2,2,1,1] = (288 : ℤ) := by
  refine certified_endpoint [([10,6,2],140),([12,4,2],120),([12,6],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164352x240298,fact3x165888x240298,fact3x133120x240298,by simp⟩

theorem fact3x526336x961194 : directEndpoint [12,8] [2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact3x2623488x3844778 : directEndpoint [12,8,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([10,8,2],210),([12,6,2],288),([12,8],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655872x961194,fact3x657408x961194,fact3x526336x961194,by simp⟩

theorem fact3x172032x240298 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,2,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact3x139264x240298 : directEndpoint [14,4] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x663552x961194 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,2,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([12,4,2],120),([14,2,2],49),([14,4],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x165888x240298,fact3x172032x240298,fact3x139264x240298,by simp⟩

theorem fact3x532480x961194 : directEndpoint [14,6] [2,2,2,2,2,2,2,2,2,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact3x2629632x3844778 : directEndpoint [14,6,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (525 : ℤ) := by
  refine certified_endpoint [([12,6,2],288),([14,4,2],189),([14,6],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x657408x961194,fact3x663552x961194,fact3x532480x961194,by simp⟩

theorem fact3x2105344x3844778 : directEndpoint [14,8] [2,2,2,2,2,2,2,2,2,2,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([12,8],42),([14,6],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x526336x961194,fact3x532480x961194,by simp⟩

theorem fact3x10493952x15379114 : directEndpoint [14,8,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (1155 : ℤ) := by
  refine certified_endpoint [([12,8,2],540),([14,6,2],525),([14,8],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2623488x3844778,fact3x2629632x3844778,fact3x2105344x3844778,by simp⟩

theorem fact3x688128x961194 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact3x557056x961194 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact3x2654208x3844778 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([14,4,2],189),([16,2,2],64),([16,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x663552x961194,fact3x688128x961194,fact3x557056x961194,by simp⟩

theorem fact3x2129920x3844778 : directEndpoint [16,6] [2,2,2,2,2,2,2,2,2,2,1,1] = (75 : ℤ) := by
  decide +kernel

theorem fact3x10518528x15379114 : directEndpoint [16,6,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (880 : ℤ) := by
  refine certified_endpoint [([14,6,2],525),([16,4,2],280),([16,6],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2629632x3844778,fact3x2654208x3844778,fact3x2129920x3844778,by simp⟩

theorem fact3x8421376x15379114 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([14,8],90),([16,6],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2105344x3844778,fact3x2129920x3844778,by simp⟩

theorem fact3x41975808x61516458 : directEndpoint [16,8,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (2200 : ℤ) := by
  refine certified_endpoint [([14,8,2],1155),([16,6,2],880),([16,8],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10493952x15379114,fact3x10518528x15379114,fact3x8421376x15379114,by simp⟩

theorem fact3x41024x65450 : directEndpoint [7,7,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (158 : ℤ) := by
  decide +kernel

theorem fact3x41088x65450 : directEndpoint [8,6,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (384 : ℤ) := by
  decide +kernel

theorem fact3x32896x65450 : directEndpoint [8,8] [2,2,2,2,1,1,1,1,1,1,1,1] = (46 : ℤ) := by
  decide +kernel

theorem fact3x163968x261802 : directEndpoint [8,8,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (272 : ℤ) := by
  refine certified_endpoint [([7,7,2],158),([8,6,2],384),([8,8],46)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x65450,fact3x41088x65450,fact3x32896x65450,by simp⟩

theorem fact3x41472x65450 : directEndpoint [10,4,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (364 : ℤ) := by
  decide +kernel

theorem fact3x33280x65450 : directEndpoint [10,6] [2,2,2,2,1,1,1,1,1,1,1,1] = (152 : ℤ) := by
  decide +kernel

theorem fact3x164352x261802 : directEndpoint [10,6,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (900 : ℤ) := by
  refine certified_endpoint [([8,6,2],384),([10,4,2],364),([10,6],152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41088x65450,fact3x41472x65450,fact3x33280x65450,by simp⟩

theorem fact3x131584x261802 : directEndpoint [10,8] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem fact3x655872x1047210 : directEndpoint [10,8,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1370 : ℤ) := by
  refine certified_endpoint [([8,8,2],272),([10,6,2],900),([10,8],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x261802,fact3x164352x261802,fact3x131584x261802,by simp⟩

theorem fact3x43008x65450 : directEndpoint [12,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact3x34816x65450 : directEndpoint [12,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (100 : ℤ) := by
  decide +kernel

theorem fact3x165888x261802 : directEndpoint [12,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([10,4,2],364),([12,2,2],64),([12,4],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41472x65450,fact3x43008x65450,fact3x34816x65450,by simp⟩

theorem fact3x133120x261802 : directEndpoint [12,6] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  decide +kernel

theorem fact3x657408x1047210 : directEndpoint [12,6,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([10,6,2],900),([12,4,2],528),([12,6],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164352x261802,fact3x165888x261802,fact3x133120x261802,by simp⟩

theorem fact3x526336x1047210 : directEndpoint [12,8] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (450 : ℤ) := by
  decide +kernel

theorem fact3x2623488x4188842 : directEndpoint [12,8,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3500 : ℤ) := by
  refine certified_endpoint [([10,8,2],1370),([12,6,2],1680),([12,8],450)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655872x1047210,fact3x657408x1047210,fact3x526336x1047210,by simp⟩

theorem fact3x172032x261802 : directEndpoint [14,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (71 : ℤ) := by
  decide +kernel

theorem fact3x139264x261802 : directEndpoint [14,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact3x663552x1047210 : directEndpoint [14,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (723 : ℤ) := by
  refine certified_endpoint [([12,4,2],528),([14,2,2],71),([14,4],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x165888x261802,fact3x172032x261802,fact3x139264x261802,by simp⟩

theorem fact3x532480x1047210 : directEndpoint [14,6] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (376 : ℤ) := by
  decide +kernel

theorem fact3x2629632x4188842 : directEndpoint [14,6,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2779 : ℤ) := by
  refine certified_endpoint [([12,6,2],1680),([14,4,2],723),([14,6],376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x657408x1047210,fact3x663552x1047210,fact3x532480x1047210,by simp⟩

theorem fact3x2105344x4188842 : directEndpoint [14,8] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (826 : ℤ) := by
  refine certified_endpoint [([12,8],450),([14,6],376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x526336x1047210,fact3x532480x1047210,by simp⟩

theorem fact3x10493952x16755370 : directEndpoint [14,8,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (7105 : ℤ) := by
  refine certified_endpoint [([12,8,2],3500),([14,6,2],2779),([14,8],826)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2623488x4188842,fact3x2629632x4188842,fact3x2105344x4188842,by simp⟩

theorem fact3x688128x1047210 : directEndpoint [16,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact3x557056x1047210 : directEndpoint [16,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (149 : ℤ) := by
  decide +kernel

theorem fact3x2654208x4188842 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([14,4,2],723),([16,2,2],80),([16,4],149)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x663552x1047210,fact3x688128x1047210,fact3x557056x1047210,by simp⟩

theorem fact3x2129920x4188842 : directEndpoint [16,6] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (525 : ℤ) := by
  decide +kernel

theorem fact3x10518528x16755370 : directEndpoint [16,6,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (4256 : ℤ) := by
  refine certified_endpoint [([14,6,2],2779),([16,4,2],952),([16,6],525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2629632x4188842,fact3x2654208x4188842,fact3x2129920x4188842,by simp⟩

theorem fact3x8421376x16755370 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1351 : ℤ) := by
  refine certified_endpoint [([14,8],826),([16,6],525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2105344x4188842,fact3x2129920x4188842,by simp⟩

theorem fact3x41975808x67021482 : directEndpoint [16,8,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (12712 : ℤ) := by
  refine certified_endpoint [([14,8,2],7105),([16,6,2],4256),([16,8],1351)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10493952x16755370,fact3x10518528x16755370,fact3x8421376x16755370,by simp⟩

theorem fact3x41216x64170 : directEndpoint [9,5,2] [2,2,2,2,2,2,1,1,1,1] = (72 : ℤ) := by
  decide +kernel

theorem fact3x33024x64170 : directEndpoint [9,7] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x164096x256682 : directEndpoint [9,7,2] [2,2,2,2,2,2,2,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([7,7,2],30),([9,5,2],72),([9,7],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x64170,fact3x41216x64170,fact3x33024x64170,by simp⟩

theorem fact3x131328x256682 : directEndpoint [9,9] [2,2,2,2,2,2,2,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x655616x1026730 : directEndpoint [9,9,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([8,8,2],28),([9,7,2],126),([9,9],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x256682,fact3x164096x256682,fact3x131328x256682,by simp⟩

theorem fact3x164864x256682 : directEndpoint [11,5,2] [2,2,2,2,2,2,2,1,1,1,1] = (140 : ℤ) := by
  decide +kernel

theorem fact3x132096x256682 : directEndpoint [11,7] [2,2,2,2,2,2,2,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x656384x1026730 : directEndpoint [11,7,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (322 : ℤ) := by
  refine certified_endpoint [([9,7,2],126),([11,5,2],140),([11,7],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164096x256682,fact3x164864x256682,fact3x132096x256682,by simp⟩

theorem fact3x525312x1026730 : directEndpoint [11,9] [2,2,2,2,2,2,2,2,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact3x2622464x4106922 : directEndpoint [11,9,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([9,9,2],112),([11,7,2],322),([11,9],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1026730,fact3x656384x1026730,fact3x525312x1026730,by simp⟩

theorem fact3x167936x256682 : directEndpoint [13,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem fact3x135168x256682 : directEndpoint [13,5] [2,2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact3x659456x1026730 : directEndpoint [13,5,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([11,5,2],140),([13,3,2],52),([13,5],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164864x256682,fact3x167936x256682,fact3x135168x256682,by simp⟩

theorem fact3x528384x1026730 : directEndpoint [13,7] [2,2,2,2,2,2,2,2,1,1,1,1] = (104 : ℤ) := by
  decide +kernel

theorem fact3x2625536x4106922 : directEndpoint [13,7,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (666 : ℤ) := by
  refine certified_endpoint [([11,7,2],322),([13,5,2],240),([13,7],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x656384x1026730,fact3x659456x1026730,fact3x528384x1026730,by simp⟩

theorem fact3x2101248x4106922 : directEndpoint [13,9] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (174 : ℤ) := by
  refine certified_endpoint [([11,9],70),([13,7],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x525312x1026730,fact3x528384x1026730,by simp⟩

theorem fact3x10489856x16427690 : directEndpoint [13,9,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (1344 : ℤ) := by
  refine certified_endpoint [([11,9,2],504),([13,7,2],666),([13,9],174)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2622464x4106922,fact3x2625536x4106922,fact3x2101248x4106922,by simp⟩

theorem fact3x671744x1026730 : directEndpoint [15,3,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (71 : ℤ) := by
  decide +kernel

theorem fact3x540672x1026730 : directEndpoint [15,5] [2,2,2,2,2,2,2,2,1,1,1,1] = (67 : ℤ) := by
  decide +kernel

theorem fact3x2637824x4106922 : directEndpoint [15,5,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([13,5,2],240),([15,3,2],71),([15,5],67)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x659456x1026730,fact3x671744x1026730,fact3x540672x1026730,by simp⟩

theorem fact3x2113536x4106922 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (171 : ℤ) := by
  refine certified_endpoint [([13,7],104),([15,5],67)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x528384x1026730,fact3x540672x1026730,by simp⟩

theorem fact3x10502144x16427690 : directEndpoint [15,7,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (1215 : ℤ) := by
  refine certified_endpoint [([13,7,2],666),([15,5,2],378),([15,7],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2625536x4106922,fact3x2637824x4106922,fact3x2113536x4106922,by simp⟩

theorem fact3x8404992x16427690 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (345 : ℤ) := by
  refine certified_endpoint [([13,9],174),([15,7],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2101248x4106922,fact3x2113536x4106922,by simp⟩

theorem fact3x41959424x65710762 : directEndpoint [15,9,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (2904 : ℤ) := by
  refine certified_endpoint [([13,9,2],1344),([15,7,2],1215),([15,9],345)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10489856x16427690,fact3x10502144x16427690,fact3x8404992x16427690,by simp⟩

theorem fact3x41216x65194 : directEndpoint [9,5,2] [2,2,2,2,2,1,1,1,1,1,1] = (140 : ℤ) := by
  decide +kernel

theorem fact3x33024x65194 : directEndpoint [9,7] [2,2,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  decide +kernel

theorem fact3x164096x260778 : directEndpoint [9,7,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (234 : ℤ) := by
  refine certified_endpoint [([7,7,2],40),([9,5,2],140),([9,7],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x65194,fact3x41216x65194,fact3x33024x65194,by simp⟩

theorem fact3x131328x260778 : directEndpoint [9,9] [2,2,2,2,2,2,1,1,1,1,1,1] = (34 : ℤ) := by
  decide +kernel

theorem fact3x655616x1043114 : directEndpoint [9,9,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([8,8,2],100),([9,7,2],234),([9,9],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x260778,fact3x164096x260778,fact3x131328x260778,by simp⟩

theorem fact3x164864x260778 : directEndpoint [11,5,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (276 : ℤ) := by
  decide +kernel

theorem fact3x132096x260778 : directEndpoint [11,7] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x656384x1043114 : directEndpoint [11,7,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (630 : ℤ) := by
  refine certified_endpoint [([9,7,2],234),([11,5,2],276),([11,7],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164096x260778,fact3x164864x260778,fact3x132096x260778,by simp⟩

theorem fact3x525312x1043114 : directEndpoint [11,9] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (154 : ℤ) := by
  decide +kernel

theorem fact3x2622464x4172458 : directEndpoint [11,9,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([9,9,2],168),([11,7,2],630),([11,9],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1043114,fact3x656384x1043114,fact3x525312x1043114,by simp⟩

theorem fact3x167936x260778 : directEndpoint [13,3,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  decide +kernel

theorem fact3x135168x260778 : directEndpoint [13,5] [2,2,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem fact3x659456x1043114 : directEndpoint [13,5,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (472 : ℤ) := by
  refine certified_endpoint [([11,5,2],276),([13,3,2],100),([13,5],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164864x260778,fact3x167936x260778,fact3x135168x260778,by simp⟩

theorem fact3x528384x1043114 : directEndpoint [13,7] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  decide +kernel

theorem fact3x2625536x4172458 : directEndpoint [13,7,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1318 : ℤ) := by
  refine certified_endpoint [([11,7,2],630),([13,5,2],472),([13,7],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x656384x1043114,fact3x659456x1043114,fact3x528384x1043114,by simp⟩

theorem fact3x2101248x4172458 : directEndpoint [13,9] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (370 : ℤ) := by
  refine certified_endpoint [([11,9],154),([13,7],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x525312x1043114,fact3x528384x1043114,by simp⟩

theorem fact3x10489856x16689834 : directEndpoint [13,9,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (2640 : ℤ) := by
  refine certified_endpoint [([11,9,2],952),([13,7,2],1318),([13,9],370)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2622464x4172458,fact3x2625536x4172458,fact3x2101248x4172458,by simp⟩

theorem fact3x671744x1043114 : directEndpoint [15,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (135 : ℤ) := by
  decide +kernel

theorem fact3x540672x1043114 : directEndpoint [15,5] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (131 : ℤ) := by
  decide +kernel

theorem fact3x2637824x4172458 : directEndpoint [15,5,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (738 : ℤ) := by
  refine certified_endpoint [([13,5,2],472),([15,3,2],135),([15,5],131)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x659456x1043114,fact3x671744x1043114,fact3x540672x1043114,by simp⟩

theorem fact3x2113536x4172458 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (347 : ℤ) := by
  refine certified_endpoint [([13,7],216),([15,5],131)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x528384x1043114,fact3x540672x1043114,by simp⟩

theorem fact3x10502144x16689834 : directEndpoint [15,7,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (2403 : ℤ) := by
  refine certified_endpoint [([13,7,2],1318),([15,5,2],738),([15,7],347)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2625536x4172458,fact3x2637824x4172458,fact3x2113536x4172458,by simp⟩

theorem fact3x8404992x16689834 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (717 : ℤ) := by
  refine certified_endpoint [([13,9],370),([15,7],347)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2101248x4172458,fact3x2113536x4172458,by simp⟩

theorem fact3x41959424x66759338 : directEndpoint [15,9,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (5760 : ℤ) := by
  refine certified_endpoint [([13,9,2],2640),([15,7,2],2403),([15,9],717)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10489856x16689834,fact3x10502144x16689834,fact3x8404992x16689834,by simp⟩

theorem fact3x41216x60074 : directEndpoint [9,5,2] [2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact3x33024x60074 : directEndpoint [9,7] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x164096x240298 : directEndpoint [9,7,2] [2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([7,7,2],0),([9,5,2],28),([9,7],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x60074,fact3x41216x60074,fact3x33024x60074,by simp⟩

theorem fact3x131328x240298 : directEndpoint [9,9] [2,2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x655616x961194 : directEndpoint [9,9,2] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([8,8,2],56),([9,7,2],42),([9,9],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x240298,fact3x164096x240298,fact3x131328x240298,by simp⟩

theorem fact3x164864x240298 : directEndpoint [11,5,2] [2,2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x132096x240298 : directEndpoint [11,7] [2,2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact3x656384x961194 : directEndpoint [11,7,2] [2,2,2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([9,7,2],42),([11,5,2],56),([11,7],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164096x240298,fact3x164864x240298,fact3x132096x240298,by simp⟩

theorem fact3x525312x961194 : directEndpoint [11,9] [2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact3x2622464x3844778 : directEndpoint [11,9,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([9,9,2],0),([11,7,2],126),([11,9],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x961194,fact3x656384x961194,fact3x525312x961194,by simp⟩

theorem fact3x167936x240298 : directEndpoint [13,3,2] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x135168x240298 : directEndpoint [13,5] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x659456x961194 : directEndpoint [13,5,2] [2,2,2,2,2,2,2,2,2,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([11,5,2],56),([13,3,2],20),([13,5],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164864x240298,fact3x167936x240298,fact3x135168x240298,by simp⟩

theorem fact3x528384x961194 : directEndpoint [13,7] [2,2,2,2,2,2,2,2,2,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact3x2625536x3844778 : directEndpoint [13,7,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (270 : ℤ) := by
  refine certified_endpoint [([11,7,2],126),([13,5,2],96),([13,7],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x656384x961194,fact3x659456x961194,fact3x528384x961194,by simp⟩

theorem fact3x2101248x3844778 : directEndpoint [13,9] [2,2,2,2,2,2,2,2,2,2,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([11,9],42),([13,7],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x525312x961194,fact3x528384x961194,by simp⟩

theorem fact3x10489856x15379114 : directEndpoint [13,9,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([11,9,2],168),([13,7,2],270),([13,9],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2622464x3844778,fact3x2625536x3844778,fact3x2101248x3844778,by simp⟩

theorem fact3x671744x961194 : directEndpoint [15,3,2] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact3x540672x961194 : directEndpoint [15,5] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact3x2637824x3844778 : directEndpoint [15,5,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([13,5,2],96),([15,3,2],27),([15,5],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x659456x961194,fact3x671744x961194,fact3x540672x961194,by simp⟩

theorem fact3x2113536x3844778 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,2,2,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([13,7],48),([15,5],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x528384x961194,fact3x540672x961194,by simp⟩

theorem fact3x10502144x15379114 : directEndpoint [15,7,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (495 : ℤ) := by
  refine certified_endpoint [([13,7,2],270),([15,5,2],150),([15,7],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2625536x3844778,fact3x2637824x3844778,fact3x2113536x3844778,by simp⟩

theorem fact3x8404992x15379114 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([13,9],90),([15,7],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2101248x3844778,fact3x2113536x3844778,by simp⟩

theorem fact3x41959424x61516458 : directEndpoint [15,9,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (1188 : ℤ) := by
  refine certified_endpoint [([13,9,2],528),([15,7,2],495),([15,9],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10489856x15379114,fact3x10502144x15379114,fact3x8404992x15379114,by simp⟩

theorem fact3x41216x65450 : directEndpoint [9,5,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  decide +kernel

theorem fact3x33024x65450 : directEndpoint [9,7] [2,2,2,2,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x164096x261802 : directEndpoint [9,7,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (726 : ℤ) := by
  refine certified_endpoint [([7,7,2],158),([9,5,2],448),([9,7],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x65450,fact3x41216x65450,fact3x33024x65450,by simp⟩

theorem fact3x131328x261802 : directEndpoint [9,9] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (74 : ℤ) := by
  decide +kernel

theorem fact3x655616x1047210 : directEndpoint [9,9,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([8,8,2],272),([9,7,2],726),([9,9],74)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x261802,fact3x164096x261802,fact3x131328x261802,by simp⟩

theorem fact3x164864x261802 : directEndpoint [11,5,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (784 : ℤ) := by
  decide +kernel

theorem fact3x132096x261802 : directEndpoint [11,7] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (260 : ℤ) := by
  decide +kernel

theorem fact3x656384x1047210 : directEndpoint [11,7,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1770 : ℤ) := by
  refine certified_endpoint [([9,7,2],726),([11,5,2],784),([11,7],260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164096x261802,fact3x164864x261802,fact3x132096x261802,by simp⟩

theorem fact3x525312x1047210 : directEndpoint [11,9] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (334 : ℤ) := by
  decide +kernel

theorem fact3x2622464x4188842 : directEndpoint [11,9,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2632 : ℤ) := by
  refine certified_endpoint [([9,9,2],528),([11,7,2],1770),([11,9],334)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1047210,fact3x656384x1047210,fact3x525312x1047210,by simp⟩

theorem fact3x167936x261802 : directEndpoint [13,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  decide +kernel

theorem fact3x135168x261802 : directEndpoint [13,5] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  decide +kernel

theorem fact3x659456x1047210 : directEndpoint [13,5,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  refine certified_endpoint [([11,5,2],784),([13,3,2],252),([13,5],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164864x261802,fact3x167936x261802,fact3x135168x261802,by simp⟩

theorem fact3x528384x1047210 : directEndpoint [13,7] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (456 : ℤ) := by
  decide +kernel

theorem fact3x2625536x4188842 : directEndpoint [13,7,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3458 : ℤ) := by
  refine certified_endpoint [([11,7,2],1770),([13,5,2],1232),([13,7],456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x656384x1047210,fact3x659456x1047210,fact3x528384x1047210,by simp⟩

theorem fact3x2101248x4188842 : directEndpoint [13,9] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (790 : ℤ) := by
  refine certified_endpoint [([11,9],334),([13,7],456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x525312x1047210,fact3x528384x1047210,by simp⟩

theorem fact3x10489856x16755370 : directEndpoint [13,9,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (6880 : ℤ) := by
  refine certified_endpoint [([11,9,2],2632),([13,7,2],3458),([13,9],790)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2622464x4188842,fact3x2625536x4188842,fact3x2101248x4188842,by simp⟩

theorem fact3x671744x1047210 : directEndpoint [15,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (315 : ℤ) := by
  decide +kernel

theorem fact3x540672x1047210 : directEndpoint [15,5] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (259 : ℤ) := by
  decide +kernel

theorem fact3x2637824x4188842 : directEndpoint [15,5,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1806 : ℤ) := by
  refine certified_endpoint [([13,5,2],1232),([15,3,2],315),([15,5],259)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x659456x1047210,fact3x671744x1047210,fact3x540672x1047210,by simp⟩

theorem fact3x2113536x4188842 : directEndpoint [15,7] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (715 : ℤ) := by
  refine certified_endpoint [([13,7],456),([15,5],259)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x528384x1047210,fact3x540672x1047210,by simp⟩

theorem fact3x10502144x16755370 : directEndpoint [15,7,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (5979 : ℤ) := by
  refine certified_endpoint [([13,7,2],3458),([15,5,2],1806),([15,7],715)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2625536x4188842,fact3x2637824x4188842,fact3x2113536x4188842,by simp⟩

theorem fact3x8404992x16755370 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1505 : ℤ) := by
  refine certified_endpoint [([13,9],790),([15,7],715)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2101248x4188842,fact3x2113536x4188842,by simp⟩

theorem fact3x41959424x67021482 : directEndpoint [15,9,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (14364 : ℤ) := by
  refine certified_endpoint [([13,9,2],6880),([15,7,2],5979),([15,9],1505)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10489856x16755370,fact3x10502144x16755370,fact3x8404992x16755370,by simp⟩

theorem fact3x524800x1026730 : directEndpoint [10,10] [2,2,2,2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact3x2621952x4106922 : directEndpoint [10,10,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([9,9,2],112),([10,8,2],210),([10,10],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1026730,fact3x655872x1026730,fact3x524800x1026730,by simp⟩

theorem fact3x2099200x4106922 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([10,10],28),([12,8],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1026730,fact3x526336x1026730,by simp⟩

theorem fact3x10487808x16427690 : directEndpoint [12,10,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (864 : ℤ) := by
  refine certified_endpoint [([10,10,2],126),([12,8,2],612),([12,10],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4106922,fact3x2623488x4106922,fact3x2099200x4106922,by simp⟩

theorem fact3x8396800x16427690 : directEndpoint [14,10] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (312 : ℤ) := by
  refine certified_endpoint [([12,10],126),([14,8],186)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2099200x4106922,fact3x2105344x4106922,by simp⟩

theorem fact3x41951232x65710762 : directEndpoint [14,10,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (2541 : ℤ) := by
  refine certified_endpoint [([12,10,2],864),([14,8,2],1365),([14,10],312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10487808x16427690,fact3x10493952x16427690,fact3x8396800x16427690,by simp⟩

theorem fact3x524800x1043114 : directEndpoint [10,10] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x2621952x4172458 : directEndpoint [10,10,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([9,9,2],168),([10,8,2],490),([10,10],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1043114,fact3x655872x1043114,fact3x524800x1043114,by simp⟩

theorem fact3x2099200x4172458 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (266 : ℤ) := by
  refine certified_endpoint [([10,10],56),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1043114,fact3x526336x1043114,by simp⟩

theorem fact3x10487808x16689834 : directEndpoint [12,10,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1944 : ℤ) := by
  refine certified_endpoint [([10,10,2],378),([12,8,2],1300),([12,10],266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4172458,fact3x2623488x4172458,fact3x2099200x4172458,by simp⟩

theorem fact3x8396800x16689834 : directEndpoint [14,10] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([12,10],266),([14,8],394)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2099200x4172458,fact3x2105344x4172458,by simp⟩

theorem fact3x41951232x66759338 : directEndpoint [14,10,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (5355 : ℤ) := by
  refine certified_endpoint [([12,10,2],1944),([14,8,2],2751),([14,10],660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10487808x16689834,fact3x10493952x16689834,fact3x8396800x16689834,by simp⟩

theorem fact3x524800x961194 : directEndpoint [10,10] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x2621952x3844778 : directEndpoint [10,10,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([9,9,2],0),([10,8,2],210),([10,10],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x961194,fact3x655872x961194,fact3x524800x961194,by simp⟩

theorem fact3x2099200x3844778 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,10],0),([12,8],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x961194,fact3x526336x961194,by simp⟩

theorem fact3x10487808x15379114 : directEndpoint [12,10,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (792 : ℤ) := by
  refine certified_endpoint [([10,10,2],210),([12,8,2],540),([12,10],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x3844778,fact3x2623488x3844778,fact3x2099200x3844778,by simp⟩

theorem fact3x8396800x15379114 : directEndpoint [14,10] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([12,10],42),([14,8],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2099200x3844778,fact3x2105344x3844778,by simp⟩

theorem fact3x41951232x61516458 : directEndpoint [14,10,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (2079 : ℤ) := by
  refine certified_endpoint [([12,10,2],792),([14,8,2],1155),([14,10],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10487808x15379114,fact3x10493952x15379114,fact3x8396800x15379114,by simp⟩

theorem fact3x2098176x4106922 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,10],28),([11,9],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1026730,fact3x525312x1026730,by simp⟩

theorem fact3x10486784x16427690 : directEndpoint [11,11,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([10,10,2],126),([11,9,2],504),([11,11],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4106922,fact3x2622464x4106922,fact3x2098176x4106922,by simp⟩

theorem fact3x8392704x16427690 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([11,11],42),([13,9],174)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4106922,fact3x2101248x4106922,by simp⟩

theorem fact3x41947136x65710762 : directEndpoint [13,11,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (1980 : ℤ) := by
  refine certified_endpoint [([11,11,2],420),([13,9,2],1344),([13,11],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16427690,fact3x10489856x16427690,fact3x8392704x16427690,by simp⟩

theorem fact3x2098176x4172458 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (98 : ℤ) := by
  refine certified_endpoint [([10,10],56),([11,9],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1043114,fact3x525312x1043114,by simp⟩

theorem fact3x10486784x16689834 : directEndpoint [11,11,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([10,10,2],378),([11,9,2],952),([11,11],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4172458,fact3x2622464x4172458,fact3x2098176x4172458,by simp⟩

theorem fact3x8392704x16689834 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (468 : ℤ) := by
  refine certified_endpoint [([11,11],98),([13,9],370)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4172458,fact3x2101248x4172458,by simp⟩

theorem fact3x41947136x66759338 : directEndpoint [13,11,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (3780 : ℤ) := by
  refine certified_endpoint [([11,11,2],672),([13,9,2],2640),([13,11],468)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16689834,fact3x10489856x16689834,fact3x8392704x16689834,by simp⟩

theorem fact3x2098176x3844778 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,10],0),([11,9],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x961194,fact3x525312x961194,by simp⟩

theorem fact3x10486784x15379114 : directEndpoint [11,11,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([10,10,2],210),([11,9,2],168),([11,11],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x3844778,fact3x2622464x3844778,fact3x2098176x3844778,by simp⟩

theorem fact3x8392704x15379114 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([11,11],42),([13,9],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x3844778,fact3x2101248x3844778,by simp⟩

theorem fact3x41947136x61516458 : directEndpoint [13,11,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([11,11,2],0),([13,9,2],528),([13,11],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x15379114,fact3x10489856x15379114,fact3x8392704x15379114,by simp⟩

theorem fact3x524800x1047210 : directEndpoint [10,10] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact3x2621952x4188842 : directEndpoint [10,10,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (966 : ℤ) := by
  refine certified_endpoint [([9,9,2],528),([10,8,2],1370),([10,10],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1047210,fact3x655872x1047210,fact3x524800x1047210,by simp⟩

theorem fact3x2098176x4188842 : directEndpoint [11,11] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([10,10],124),([11,9],334)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1047210,fact3x525312x1047210,by simp⟩

theorem fact3x10486784x16755370 : directEndpoint [11,11,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1876 : ℤ) := by
  refine certified_endpoint [([10,10,2],966),([11,9,2],2632),([11,11],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4188842,fact3x2622464x4188842,fact3x2098176x4188842,by simp⟩

theorem fact3x8392704x16755370 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1000 : ℤ) := by
  refine certified_endpoint [([11,11],210),([13,9],790)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4188842,fact3x2101248x4188842,by simp⟩

theorem fact3x41947136x67021482 : directEndpoint [13,11,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (9756 : ℤ) := by
  refine certified_endpoint [([11,11,2],1876),([13,9,2],6880),([13,11],1000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16755370,fact3x10489856x16755370,fact3x8392704x16755370,by simp⟩

private theorem ready23 : reuseEndpoint [(([16,8,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),2640),(([16,8,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),5120),(([16,8,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),2200),(([16,8,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),12712),(([15,9,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),2904),(([15,9,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),5760),(([15,9,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),1188),(([15,9,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),14364),(([14,10,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),2541),(([14,10,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),5355),(([14,10,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),2079),(([13,11,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),1980),(([13,11,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),3780),(([13,11,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),660),(([13,11,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),9756)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41975808x65710762,fact3x41975808x66759338,fact3x41975808x61516458,fact3x41975808x67021482,fact3x41959424x65710762,fact3x41959424x66759338,fact3x41959424x61516458,fact3x41959424x67021482,fact3x41951232x65710762,fact3x41951232x66759338,fact3x41951232x61516458,fact3x41947136x65710762,fact3x41947136x66759338,fact3x41947136x61516458,fact3x41947136x67021482,by simp⟩

theorem fact3x8390656x16427690 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([11,11],42),([12,10],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4106922,fact3x2099200x4106922,by simp⟩

theorem fact3x41945088x65710762 : directEndpoint [12,12,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([11,11,2],420),([12,10,2],864),([12,12],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16427690,fact3x10487808x16427690,fact3x8390656x16427690,by simp⟩

theorem fact3x8390656x16689834 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([11,11],98),([12,10],266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4172458,fact3x2099200x4172458,by simp⟩

theorem fact3x41945088x66759338 : directEndpoint [12,12,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1440 : ℤ) := by
  refine certified_endpoint [([11,11,2],672),([12,10,2],1944),([12,12],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16689834,fact3x10487808x16689834,fact3x8390656x16689834,by simp⟩

theorem fact3x8390656x15379114 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([11,11],42),([12,10],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x3844778,fact3x2099200x3844778,by simp⟩

theorem fact3x41945088x61516458 : directEndpoint [12,12,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (792 : ℤ) := by
  refine certified_endpoint [([11,11,2],0),([12,10,2],792),([12,12],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x15379114,fact3x10487808x15379114,fact3x8390656x15379114,by simp⟩

theorem fact3x2099200x4188842 : directEndpoint [12,10] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (574 : ℤ) := by
  refine certified_endpoint [([10,10],124),([12,8],450)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1047210,fact3x526336x1047210,by simp⟩

theorem fact3x10487808x16755370 : directEndpoint [12,10,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (5040 : ℤ) := by
  refine certified_endpoint [([10,10,2],966),([12,8,2],3500),([12,10],574)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4188842,fact3x2623488x4188842,fact3x2099200x4188842,by simp⟩

theorem fact3x8390656x16755370 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (364 : ℤ) := by
  refine certified_endpoint [([11,11],210),([12,10],574)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4188842,fact3x2099200x4188842,by simp⟩

theorem fact3x41945088x67021482 : directEndpoint [12,12,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3528 : ℤ) := by
  refine certified_endpoint [([11,11,2],1876),([12,10,2],5040),([12,12],364)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16755370,fact3x10487808x16755370,fact3x8390656x16755370,by simp⟩

theorem fact3x41024x65514 : directEndpoint [7,7,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  decide +kernel

theorem fact3x41088x65514 : directEndpoint [8,6,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1464 : ℤ) := by
  decide +kernel

theorem fact3x32896x65514 : directEndpoint [8,8] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (104 : ℤ) := by
  decide +kernel

theorem fact3x163968x262058 : directEndpoint [8,8,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (992 : ℤ) := by
  refine certified_endpoint [([7,7,2],576),([8,6,2],1464),([8,8],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x65514,fact3x41088x65514,fact3x32896x65514,by simp⟩

theorem fact3x41216x65514 : directEndpoint [9,5,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1692 : ℤ) := by
  decide +kernel

theorem fact3x33024x65514 : directEndpoint [9,7] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (270 : ℤ) := by
  decide +kernel

theorem fact3x164096x262058 : directEndpoint [9,7,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2538 : ℤ) := by
  refine certified_endpoint [([7,7,2],576),([9,5,2],1692),([9,7],270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x65514,fact3x41216x65514,fact3x33024x65514,by simp⟩

theorem fact3x131328x262058 : directEndpoint [9,9] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (166 : ℤ) := by
  decide +kernel

theorem fact3x655616x1048234 : directEndpoint [9,9,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1712 : ℤ) := by
  refine certified_endpoint [([8,8,2],992),([9,7,2],2538),([9,9],166)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x262058,fact3x164096x262058,fact3x131328x262058,by simp⟩

theorem fact3x41472x65514 : directEndpoint [10,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1302 : ℤ) := by
  decide +kernel

theorem fact3x33280x65514 : directEndpoint [10,6] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (334 : ℤ) := by
  decide +kernel

theorem fact3x164352x262058 : directEndpoint [10,6,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3100 : ℤ) := by
  refine certified_endpoint [([8,6,2],1464),([10,4,2],1302),([10,6],334)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41088x65514,fact3x41472x65514,fact3x33280x65514,by simp⟩

theorem fact3x131584x262058 : directEndpoint [10,8] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (438 : ℤ) := by
  decide +kernel

theorem fact3x655872x1048234 : directEndpoint [10,8,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (4530 : ℤ) := by
  refine certified_endpoint [([8,8,2],992),([10,6,2],3100),([10,8],438)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x262058,fact3x164352x262058,fact3x131584x262058,by simp⟩

theorem fact3x524800x1048234 : directEndpoint [10,10] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (272 : ℤ) := by
  decide +kernel

theorem fact3x2621952x4192938 : directEndpoint [10,10,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3090 : ℤ) := by
  refine certified_endpoint [([9,9,2],1712),([10,8,2],4530),([10,10],272)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1048234,fact3x655872x1048234,fact3x524800x1048234,by simp⟩

theorem fact3x164864x262058 : directEndpoint [11,5,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2688 : ℤ) := by
  decide +kernel

theorem fact3x132096x262058 : directEndpoint [11,7] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (564 : ℤ) := by
  decide +kernel

theorem fact3x656384x1048234 : directEndpoint [11,7,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5790 : ℤ) := by
  refine certified_endpoint [([9,7,2],2538),([11,5,2],2688),([11,7],564)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164096x262058,fact3x164864x262058,fact3x132096x262058,by simp⟩

theorem fact3x525312x1048234 : directEndpoint [11,9] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (730 : ℤ) := by
  decide +kernel

theorem fact3x2622464x4192938 : directEndpoint [11,9,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (8232 : ℤ) := by
  refine certified_endpoint [([9,9,2],1712),([11,7,2],5790),([11,9],730)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x1048234,fact3x656384x1048234,fact3x525312x1048234,by simp⟩

theorem fact3x2098176x4192938 : directEndpoint [11,11] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (458 : ℤ) := by
  refine certified_endpoint [([10,10],272),([11,9],730)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1048234,fact3x525312x1048234,by simp⟩

theorem fact3x10486784x16771754 : directEndpoint [11,11,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5600 : ℤ) := by
  refine certified_endpoint [([10,10,2],3090),([11,9,2],8232),([11,11],458)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4192938,fact3x2622464x4192938,fact3x2098176x4192938,by simp⟩

theorem fact3x43008x65514 : directEndpoint [12,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (228 : ℤ) := by
  decide +kernel

theorem fact3x34816x65514 : directEndpoint [12,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem fact3x165888x262058 : directEndpoint [12,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([10,4,2],1302),([12,2,2],228),([12,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41472x65514,fact3x43008x65514,fact3x34816x65514,by simp⟩

theorem fact3x133120x262058 : directEndpoint [12,6] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (532 : ℤ) := by
  decide +kernel

theorem fact3x657408x1048234 : directEndpoint [12,6,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5360 : ℤ) := by
  refine certified_endpoint [([10,6,2],3100),([12,4,2],1728),([12,6],532)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164352x262058,fact3x165888x262058,fact3x133120x262058,by simp⟩

theorem fact3x526336x1048234 : directEndpoint [12,8] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (970 : ℤ) := by
  decide +kernel

theorem fact3x2623488x4192938 : directEndpoint [12,8,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (10860 : ℤ) := by
  refine certified_endpoint [([10,8,2],4530),([12,6,2],5360),([12,8],970)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655872x1048234,fact3x657408x1048234,fact3x526336x1048234,by simp⟩

theorem fact3x2099200x4192938 : directEndpoint [12,10] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1242 : ℤ) := by
  refine certified_endpoint [([10,10],272),([12,8],970)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x1048234,fact3x526336x1048234,by simp⟩

theorem fact3x10487808x16771754 : directEndpoint [12,10,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (15192 : ℤ) := by
  refine certified_endpoint [([10,10,2],3090),([12,8,2],10860),([12,10],1242)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x4192938,fact3x2623488x4192938,fact3x2099200x4192938,by simp⟩

theorem fact3x8390656x16771754 : directEndpoint [12,12] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (784 : ℤ) := by
  refine certified_endpoint [([11,11],458),([12,10],1242)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x4192938,fact3x2099200x4192938,by simp⟩

theorem fact3x41945088x67087018 : directEndpoint [12,12,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (10376 : ℤ) := by
  refine certified_endpoint [([11,11,2],5600),([12,10,2],15192),([12,12],784)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x16771754,fact3x10487808x16771754,fact3x8390656x16771754,by simp⟩

theorem fact3x41024x43690 : directEndpoint [7,7,2] [2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  decide +kernel

theorem fact3x41088x43690 : directEndpoint [8,6,2] [2,2,2,2,2,2,2,2] = (224 : ℤ) := by
  decide +kernel

theorem fact3x32896x43690 : directEndpoint [8,8] [2,2,2,2,2,2,2,2] = (70 : ℤ) := by
  decide +kernel

theorem fact3x163968x174762 : directEndpoint [8,8,2] [2,2,2,2,2,2,2,2,2] = (504 : ℤ) := by
  refine certified_endpoint [([7,7,2],-210),([8,6,2],224),([8,8],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x43690,fact3x41088x43690,fact3x32896x43690,by simp⟩

theorem fact3x41216x43690 : directEndpoint [9,5,2] [2,2,2,2,2,2,2,2] = (-112 : ℤ) := by
  decide +kernel

theorem fact3x33024x43690 : directEndpoint [9,7] [2,2,2,2,2,2,2,2] = (-56 : ℤ) := by
  decide +kernel

theorem fact3x164096x174762 : directEndpoint [9,7,2] [2,2,2,2,2,2,2,2,2] = (-378 : ℤ) := by
  refine certified_endpoint [([7,7,2],-210),([9,5,2],-112),([9,7],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41024x43690,fact3x41216x43690,fact3x33024x43690,by simp⟩

theorem fact3x131328x174762 : directEndpoint [9,9] [2,2,2,2,2,2,2,2,2] = (-126 : ℤ) := by
  decide +kernel

theorem fact3x655616x699050 : directEndpoint [9,9,2] [2,2,2,2,2,2,2,2,2,2] = (-1008 : ℤ) := by
  refine certified_endpoint [([8,8,2],504),([9,7,2],-378),([9,9],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x174762,fact3x164096x174762,fact3x131328x174762,by simp⟩

theorem fact3x41472x43690 : directEndpoint [10,4,2] [2,2,2,2,2,2,2,2] = (140 : ℤ) := by
  decide +kernel

theorem fact3x33280x43690 : directEndpoint [10,6] [2,2,2,2,2,2,2,2] = (56 : ℤ) := by
  decide +kernel

theorem fact3x164352x174762 : directEndpoint [10,6,2] [2,2,2,2,2,2,2,2,2] = (420 : ℤ) := by
  refine certified_endpoint [([8,6,2],224),([10,4,2],140),([10,6],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41088x43690,fact3x41472x43690,fact3x33280x43690,by simp⟩

theorem fact3x131584x174762 : directEndpoint [10,8] [2,2,2,2,2,2,2,2,2] = (126 : ℤ) := by
  decide +kernel

theorem fact3x655872x699050 : directEndpoint [10,8,2] [2,2,2,2,2,2,2,2,2,2] = (1050 : ℤ) := by
  refine certified_endpoint [([8,8,2],504),([10,6,2],420),([10,8],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x163968x174762,fact3x164352x174762,fact3x131584x174762,by simp⟩

theorem fact3x524800x699050 : directEndpoint [10,10] [2,2,2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  decide +kernel

theorem fact3x2621952x2796202 : directEndpoint [10,10,2] [2,2,2,2,2,2,2,2,2,2,2] = (2310 : ℤ) := by
  refine certified_endpoint [([9,9,2],-1008),([10,8,2],1050),([10,10],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x699050,fact3x655872x699050,fact3x524800x699050,by simp⟩

theorem fact3x164864x174762 : directEndpoint [11,5,2] [2,2,2,2,2,2,2,2,2] = (-168 : ℤ) := by
  decide +kernel

theorem fact3x132096x174762 : directEndpoint [11,7] [2,2,2,2,2,2,2,2,2] = (-84 : ℤ) := by
  decide +kernel

theorem fact3x656384x699050 : directEndpoint [11,7,2] [2,2,2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([9,7,2],-378),([11,5,2],-168),([11,7],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164096x174762,fact3x164864x174762,fact3x132096x174762,by simp⟩

theorem fact3x525312x699050 : directEndpoint [11,9] [2,2,2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  decide +kernel

theorem fact3x2622464x2796202 : directEndpoint [11,9,2] [2,2,2,2,2,2,2,2,2,2,2] = (-1848 : ℤ) := by
  refine certified_endpoint [([9,9,2],-1008),([11,7,2],-630),([11,9],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655616x699050,fact3x656384x699050,fact3x525312x699050,by simp⟩

theorem fact3x2098176x2796202 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,2,2,2] = (-462 : ℤ) := by
  refine certified_endpoint [([10,10],252),([11,9],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x699050,fact3x525312x699050,by simp⟩

theorem fact3x10486784x11184810 : directEndpoint [11,11,2] [2,2,2,2,2,2,2,2,2,2,2,2] = (-4620 : ℤ) := by
  refine certified_endpoint [([10,10,2],2310),([11,9,2],-1848),([11,11],-462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x2796202,fact3x2622464x2796202,fact3x2098176x2796202,by simp⟩

theorem fact3x43008x43690 : directEndpoint [12,2,2] [2,2,2,2,2,2,2,2] = (48 : ℤ) := by
  decide +kernel

theorem fact3x34816x43690 : directEndpoint [12,4] [2,2,2,2,2,2,2,2] = (28 : ℤ) := by
  decide +kernel

theorem fact3x165888x174762 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,2,2] = (216 : ℤ) := by
  refine certified_endpoint [([10,4,2],140),([12,2,2],48),([12,4],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41472x43690,fact3x43008x43690,fact3x34816x43690,by simp⟩

theorem fact3x133120x174762 : directEndpoint [12,6] [2,2,2,2,2,2,2,2,2] = (84 : ℤ) := by
  decide +kernel

theorem fact3x657408x699050 : directEndpoint [12,6,2] [2,2,2,2,2,2,2,2,2,2] = (720 : ℤ) := by
  refine certified_endpoint [([10,6,2],420),([12,4,2],216),([12,6],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x164352x174762,fact3x165888x174762,fact3x133120x174762,by simp⟩

theorem fact3x526336x699050 : directEndpoint [12,8] [2,2,2,2,2,2,2,2,2,2] = (210 : ℤ) := by
  decide +kernel

theorem fact3x2623488x2796202 : directEndpoint [12,8,2] [2,2,2,2,2,2,2,2,2,2,2] = (1980 : ℤ) := by
  refine certified_endpoint [([10,8,2],1050),([12,6,2],720),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x655872x699050,fact3x657408x699050,fact3x526336x699050,by simp⟩

theorem fact3x2099200x2796202 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,2,2,2] = (462 : ℤ) := by
  refine certified_endpoint [([10,10],252),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x524800x699050,fact3x526336x699050,by simp⟩

theorem fact3x10487808x11184810 : directEndpoint [12,10,2] [2,2,2,2,2,2,2,2,2,2,2,2] = (4752 : ℤ) := by
  refine certified_endpoint [([10,10,2],2310),([12,8,2],1980),([12,10],462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2621952x2796202,fact3x2623488x2796202,fact3x2099200x2796202,by simp⟩

theorem fact3x8390656x11184810 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,2,2,2] = (924 : ℤ) := by
  refine certified_endpoint [([11,11],-462),([12,10],462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2098176x2796202,fact3x2099200x2796202,by simp⟩

theorem fact3x41945088x44739242 : directEndpoint [12,12,2] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (10296 : ℤ) := by
  refine certified_endpoint [([11,11,2],-4620),([12,10,2],4752),([12,12],924)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x10486784x11184810,fact3x10487808x11184810,fact3x8390656x11184810,by simp⟩

private theorem ready24 : reuseEndpoint [(([12,12,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),528),(([12,12,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),1440),(([12,12,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),792),(([12,12,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),3528),(([12,12,2],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),10376),(([12,12,2],[2,2,2,2,2,2,2,2,2,2,2,2,2]),10296)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x41945088x65710762,fact3x41945088x66759338,fact3x41945088x61516458,fact3x41945088x67021482,fact3x41945088x67087018,fact3x41945088x44739242,by simp⟩

theorem fact3x36992x64170 : directEndpoint [8,5,3] [2,2,2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x37376x64170 : directEndpoint [10,3,3] [2,2,2,2,2,2,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact3x49664x64170 : directEndpoint [10,5,1] [2,2,2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x147968x256682 : directEndpoint [10,5,3] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([8,5,3],8),([10,3,3],-16),([10,5,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x36992x64170,fact3x37376x64170,fact3x49664x64170,by simp⟩

theorem fact3x51200x64170 : directEndpoint [12,3,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x149504x256682 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([10,3,3],-16),([12,2,2],24),([12,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37376x64170,fact3x43008x64170,fact3x51200x64170,by simp⟩

theorem fact3x198656x256682 : directEndpoint [12,5,1] [2,2,2,2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x591872x1026730 : directEndpoint [12,5,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([10,5,3],0),([12,3,3],-40),([12,5,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147968x256682,fact3x149504x256682,fact3x198656x256682,by simp⟩

theorem fact3x204800x256682 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact3x598016x1026730 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (-78 : ℤ) := by
  refine certified_endpoint [([12,3,3],-40),([14,2,2],35),([14,3,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x149504x256682,fact3x172032x256682,fact3x204800x256682,by simp⟩

theorem fact3x794624x1026730 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([12,5,1],8),([14,3,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x198656x256682,fact3x204800x256682,by simp⟩

theorem fact3x2367488x4106922 : directEndpoint [14,5,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-105 : ℤ) := by
  refine certified_endpoint [([12,5,3],-32),([14,3,3],-78),([14,5,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x591872x1026730,fact3x598016x1026730,fact3x794624x1026730,by simp⟩

theorem fact3x819200x1026730 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact3x2392064x4106922 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-133 : ℤ) := by
  refine certified_endpoint [([14,3,3],-78),([16,2,2],48),([16,3,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x598016x1026730,fact3x688128x1026730,fact3x819200x1026730,by simp⟩

theorem fact3x3178496x4106922 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([14,5,1],5),([16,3,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x794624x1026730,fact3x819200x1026730,by simp⟩

theorem fact3x9469952x16427690 : directEndpoint [16,5,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([14,5,3],-105),([16,3,3],-133),([16,5,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2367488x4106922,fact3x2392064x4106922,fact3x3178496x4106922,by simp⟩

theorem fact3x917504x1026730 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem fact3x655360x1026730 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact3x2752512x4106922 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([16,2,2],48),([18,1,1],-5),([18,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x688128x1026730,fact3x917504x1026730,fact3x655360x1026730,by simp⟩

theorem fact3x3276800x4106922 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem fact3x9568256x16427690 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-208 : ℤ) := by
  refine certified_endpoint [([16,3,3],-133),([18,2,2],63),([18,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2392064x4106922,fact3x2752512x4106922,fact3x3276800x4106922,by simp⟩

theorem fact3x12713984x16427690 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([16,5,1],-2),([18,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3178496x4106922,fact3x3276800x4106922,by simp⟩

theorem fact3x37879808x65710762 : directEndpoint [18,5,3] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-462 : ℤ) := by
  refine certified_endpoint [([16,5,3],-240),([18,3,3],-208),([18,5,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9469952x16427690,fact3x9568256x16427690,fact3x12713984x16427690,by simp⟩

theorem fact3x36992x65194 : directEndpoint [8,5,3] [2,2,2,2,2,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact3x37376x65194 : directEndpoint [10,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact3x49664x65194 : directEndpoint [10,5,1] [2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact3x147968x260778 : directEndpoint [10,5,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (264 : ℤ) := by
  refine certified_endpoint [([8,5,3],124),([10,3,3],60),([10,5,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x36992x65194,fact3x37376x65194,fact3x49664x65194,by simp⟩

theorem fact3x51200x65194 : directEndpoint [12,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact3x149504x260778 : directEndpoint [12,3,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([10,3,3],60),([12,2,2],20),([12,3,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37376x65194,fact3x43008x65194,fact3x51200x65194,by simp⟩

theorem fact3x198656x260778 : directEndpoint [12,5,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x591872x1043114 : directEndpoint [12,5,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (464 : ℤ) := by
  refine certified_endpoint [([10,5,3],264),([12,3,3],80),([12,5,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147968x260778,fact3x149504x260778,fact3x198656x260778,by simp⟩

theorem fact3x204800x260778 : directEndpoint [14,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact3x598016x1043114 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([12,3,3],80),([14,2,2],29),([14,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x149504x260778,fact3x172032x260778,fact3x204800x260778,by simp⟩

theorem fact3x794624x1043114 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([12,5,1],120),([14,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x198656x260778,fact3x204800x260778,by simp⟩

theorem fact3x2367488x4172458 : directEndpoint [14,5,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (725 : ℤ) := by
  refine certified_endpoint [([12,5,3],464),([14,3,3],96),([14,5,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x591872x1043114,fact3x598016x1043114,fact3x794624x1043114,by simp⟩

theorem fact3x819200x1043114 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact3x2392064x4172458 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (105 : ℤ) := by
  refine certified_endpoint [([14,3,3],96),([16,2,2],40),([16,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x598016x1043114,fact3x688128x1043114,fact3x819200x1043114,by simp⟩

theorem fact3x3178496x4172458 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (214 : ℤ) := by
  refine certified_endpoint [([14,5,1],165),([16,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x794624x1043114,fact3x819200x1043114,by simp⟩

theorem fact3x9469952x16689834 : directEndpoint [16,5,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1044 : ℤ) := by
  refine certified_endpoint [([14,5,3],725),([16,3,3],105),([16,5,1],214)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2367488x4172458,fact3x2392064x4172458,fact3x3178496x4172458,by simp⟩

theorem fact3x917504x1043114 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem fact3x655360x1043114 : directEndpoint [18,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x2752512x4172458 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  refine certified_endpoint [([16,2,2],40),([18,1,1],3),([18,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x688128x1043114,fact3x917504x1043114,fact3x655360x1043114,by simp⟩

theorem fact3x3276800x4172458 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem fact3x9568256x16689834 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (104 : ℤ) := by
  refine certified_endpoint [([16,3,3],105),([18,2,2],53),([18,3,1],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2392064x4172458,fact3x2752512x4172458,fact3x3276800x4172458,by simp⟩

theorem fact3x12713984x16689834 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (266 : ℤ) := by
  refine certified_endpoint [([16,5,1],214),([18,3,1],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3178496x4172458,fact3x3276800x4172458,by simp⟩

theorem fact3x37879808x66759338 : directEndpoint [18,5,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1414 : ℤ) := by
  refine certified_endpoint [([16,5,3],1044),([18,3,3],104),([18,5,1],266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9469952x16689834,fact3x9568256x16689834,fact3x12713984x16689834,by simp⟩

theorem fact3x36992x60074 : directEndpoint [8,5,3] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact3x37376x60074 : directEndpoint [10,3,3] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact3x49664x60074 : directEndpoint [10,5,1] [2,2,2,2,2,2,2,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact3x147968x240298 : directEndpoint [10,5,3] [2,2,2,2,2,2,2,2,1,1] = (-196 : ℤ) := by
  refine certified_endpoint [([8,5,3],-84),([10,3,3],-84),([10,5,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x36992x60074,fact3x37376x60074,fact3x49664x60074,by simp⟩

theorem fact3x51200x60074 : directEndpoint [12,3,1] [2,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x149504x240298 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([10,3,3],-84),([12,2,2],36),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37376x60074,fact3x43008x60074,fact3x51200x60074,by simp⟩

theorem fact3x198656x240298 : directEndpoint [12,5,1] [2,2,2,2,2,2,2,2,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem fact3x591872x961194 : directEndpoint [12,5,3] [2,2,2,2,2,2,2,2,2,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([10,5,3],-196),([12,3,3],-140),([12,5,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147968x240298,fact3x149504x240298,fact3x198656x240298,by simp⟩

theorem fact3x204800x240298 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,2,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact3x598016x961194 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,2,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([12,3,3],-140),([14,2,2],49),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x149504x240298,fact3x172032x240298,fact3x204800x240298,by simp⟩

theorem fact3x794624x961194 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,2,2,1,1] = (-75 : ℤ) := by
  refine certified_endpoint [([12,5,1],-48),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x198656x240298,fact3x204800x240298,by simp⟩

theorem fact3x2367488x3844778 : directEndpoint [14,5,3] [2,2,2,2,2,2,2,2,2,2,1,1] = (-675 : ℤ) := by
  refine certified_endpoint [([12,5,3],-384),([14,3,3],-216),([14,5,1],-75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x591872x961194,fact3x598016x961194,fact3x794624x961194,by simp⟩

theorem fact3x819200x961194 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact3x2392064x3844778 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,2,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([14,3,3],-216),([16,2,2],64),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x598016x961194,fact3x688128x961194,fact3x819200x961194,by simp⟩

theorem fact3x3178496x3844778 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-110 : ℤ) := by
  refine certified_endpoint [([14,5,1],-75),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x794624x961194,fact3x819200x961194,by simp⟩

theorem fact3x9469952x15379114 : directEndpoint [16,5,3] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1100 : ℤ) := by
  refine certified_endpoint [([14,5,3],-675),([16,3,3],-315),([16,5,1],-110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2367488x3844778,fact3x2392064x3844778,fact3x3178496x3844778,by simp⟩

theorem fact3x917504x961194 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact3x655360x961194 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,2,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x2752512x3844778 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (81 : ℤ) := by
  refine certified_endpoint [([16,2,2],64),([18,1,1],-9),([18,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x688128x961194,fact3x917504x961194,fact3x655360x961194,by simp⟩

theorem fact3x3276800x3844778 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-44 : ℤ) := by
  decide +kernel

theorem fact3x9568256x15379114 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([16,3,3],-315),([18,2,2],81),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2392064x3844778,fact3x2752512x3844778,fact3x3276800x3844778,by simp⟩

theorem fact3x12713984x15379114 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-154 : ℤ) := by
  refine certified_endpoint [([16,5,1],-110),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3178496x3844778,fact3x3276800x3844778,by simp⟩

theorem fact3x37879808x61516458 : directEndpoint [18,5,3] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1694 : ℤ) := by
  refine certified_endpoint [([16,5,3],-1100),([18,3,3],-440),([18,5,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9469952x15379114,fact3x9568256x15379114,fact3x12713984x15379114,by simp⟩

theorem fact3x36992x65450 : directEndpoint [8,5,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  decide +kernel

theorem fact3x37376x65450 : directEndpoint [10,3,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (176 : ℤ) := by
  decide +kernel

theorem fact3x49664x65450 : directEndpoint [10,5,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (332 : ℤ) := by
  decide +kernel

theorem fact3x147968x261802 : directEndpoint [10,5,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (956 : ℤ) := by
  refine certified_endpoint [([8,5,3],448),([10,3,3],176),([10,5,1],332)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x36992x65450,fact3x37376x65450,fact3x49664x65450,by simp⟩

theorem fact3x51200x65450 : directEndpoint [12,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (148 : ℤ) := by
  decide +kernel

theorem fact3x149504x261802 : directEndpoint [12,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([10,3,3],176),([12,2,2],64),([12,3,1],148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37376x65450,fact3x43008x65450,fact3x51200x65450,by simp⟩

theorem fact3x198656x261802 : directEndpoint [12,5,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (480 : ℤ) := by
  decide +kernel

theorem fact3x591872x1047210 : directEndpoint [12,5,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1696 : ℤ) := by
  refine certified_endpoint [([10,5,3],956),([12,3,3],260),([12,5,1],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147968x261802,fact3x149504x261802,fact3x198656x261802,by simp⟩

theorem fact3x204800x261802 : directEndpoint [14,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (165 : ℤ) := by
  decide +kernel

theorem fact3x598016x1047210 : directEndpoint [14,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (354 : ℤ) := by
  refine certified_endpoint [([12,3,3],260),([14,2,2],71),([14,3,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x149504x261802,fact3x172032x261802,fact3x204800x261802,by simp⟩

theorem fact3x794624x1047210 : directEndpoint [14,5,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (645 : ℤ) := by
  refine certified_endpoint [([12,5,1],480),([14,3,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x198656x261802,fact3x204800x261802,by simp⟩

theorem fact3x2367488x4188842 : directEndpoint [14,5,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2695 : ℤ) := by
  refine certified_endpoint [([12,5,3],1696),([14,3,3],354),([14,5,1],645)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x591872x1047210,fact3x598016x1047210,fact3x794624x1047210,by simp⟩

theorem fact3x819200x1047210 : directEndpoint [16,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (181 : ℤ) := by
  decide +kernel

theorem fact3x2392064x4188842 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (455 : ℤ) := by
  refine certified_endpoint [([14,3,3],354),([16,2,2],80),([16,3,1],181)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x598016x1047210,fact3x688128x1047210,fact3x819200x1047210,by simp⟩

theorem fact3x3178496x4188842 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (826 : ℤ) := by
  refine certified_endpoint [([14,5,1],645),([16,3,1],181)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x794624x1047210,fact3x819200x1047210,by simp⟩

theorem fact3x9469952x16755370 : directEndpoint [16,5,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3976 : ℤ) := by
  refine certified_endpoint [([14,5,3],2695),([16,3,3],455),([16,5,1],826)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2367488x4188842,fact3x2392064x4188842,fact3x3178496x4188842,by simp⟩

theorem fact3x917504x1047210 : directEndpoint [18,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x655360x1047210 : directEndpoint [18,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (26 : ℤ) := by
  decide +kernel

theorem fact3x2752512x4188842 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (91 : ℤ) := by
  refine certified_endpoint [([16,2,2],80),([18,1,1],15),([18,2],26)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x688128x1047210,fact3x917504x1047210,fact3x655360x1047210,by simp⟩

theorem fact3x3276800x4188842 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  decide +kernel

theorem fact3x9568256x16755370 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([16,3,3],455),([18,2,2],91),([18,3,1],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2392064x4188842,fact3x2752512x4188842,fact3x3276800x4188842,by simp⟩

theorem fact3x12713984x16755370 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1022 : ℤ) := by
  refine certified_endpoint [([16,5,1],826),([18,3,1],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3178496x4188842,fact3x3276800x4188842,by simp⟩

theorem fact3x37879808x67021482 : directEndpoint [18,5,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (5558 : ℤ) := by
  refine certified_endpoint [([16,5,3],3976),([18,3,3],560),([18,5,1],1022)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9469952x16755370,fact3x9568256x16755370,fact3x12713984x16755370,by simp⟩

theorem fact3x36992x65514 : directEndpoint [8,5,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1708 : ℤ) := by
  decide +kernel

theorem fact3x37376x65514 : directEndpoint [10,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (588 : ℤ) := by
  decide +kernel

theorem fact3x49664x65514 : directEndpoint [10,5,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1052 : ℤ) := by
  decide +kernel

theorem fact3x147968x262058 : directEndpoint [10,5,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3348 : ℤ) := by
  refine certified_endpoint [([8,5,3],1708),([10,3,3],588),([10,5,1],1052)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x36992x65514,fact3x37376x65514,fact3x49664x65514,by simp⟩

theorem fact3x51200x65514 : directEndpoint [12,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (420 : ℤ) := by
  decide +kernel

theorem fact3x149504x262058 : directEndpoint [12,3,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (780 : ℤ) := by
  refine certified_endpoint [([10,3,3],588),([12,2,2],228),([12,3,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37376x65514,fact3x43008x65514,fact3x51200x65514,by simp⟩

theorem fact3x198656x262058 : directEndpoint [12,5,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1472 : ℤ) := by
  decide +kernel

theorem fact3x591872x1048234 : directEndpoint [12,5,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5600 : ℤ) := by
  refine certified_endpoint [([10,5,3],3348),([12,3,3],780),([12,5,1],1472)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147968x262058,fact3x149504x262058,fact3x198656x262058,by simp⟩

theorem fact3x172032x262058 : directEndpoint [14,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (233 : ℤ) := by
  decide +kernel

theorem fact3x204800x262058 : directEndpoint [14,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (453 : ℤ) := by
  decide +kernel

theorem fact3x598016x1048234 : directEndpoint [14,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1000 : ℤ) := by
  refine certified_endpoint [([12,3,3],780),([14,2,2],233),([14,3,1],453)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x149504x262058,fact3x172032x262058,fact3x204800x262058,by simp⟩

theorem fact3x794624x1048234 : directEndpoint [14,5,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1925 : ℤ) := by
  refine certified_endpoint [([12,5,1],1472),([14,3,1],453)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x198656x262058,fact3x204800x262058,by simp⟩

theorem fact3x2367488x4192938 : directEndpoint [14,5,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (8525 : ℤ) := by
  refine certified_endpoint [([12,5,3],5600),([14,3,3],1000),([14,5,1],1925)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x591872x1048234,fact3x598016x1048234,fact3x794624x1048234,by simp⟩

theorem fact3x688128x1048234 : directEndpoint [16,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (240 : ℤ) := by
  decide +kernel

theorem fact3x819200x1048234 : directEndpoint [16,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (485 : ℤ) := by
  decide +kernel

theorem fact3x2392064x4192938 : directEndpoint [16,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1245 : ℤ) := by
  refine certified_endpoint [([14,3,3],1000),([16,2,2],240),([16,3,1],485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x598016x1048234,fact3x688128x1048234,fact3x819200x1048234,by simp⟩

theorem fact3x3178496x4192938 : directEndpoint [16,5,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2410 : ℤ) := by
  refine certified_endpoint [([14,5,1],1925),([16,3,1],485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x794624x1048234,fact3x819200x1048234,by simp⟩

theorem fact3x9469952x16771754 : directEndpoint [16,5,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (12180 : ℤ) := by
  refine certified_endpoint [([14,5,3],8525),([16,3,3],1245),([16,5,1],2410)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2367488x4192938,fact3x2392064x4192938,fact3x3178496x4192938,by simp⟩

theorem fact3x917504x1048234 : directEndpoint [18,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (31 : ℤ) := by
  decide +kernel

theorem fact3x655360x1048234 : directEndpoint [18,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact3x2752512x4192938 : directEndpoint [18,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (249 : ℤ) := by
  refine certified_endpoint [([16,2,2],240),([18,1,1],31),([18,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x688128x1048234,fact3x917504x1048234,fact3x655360x1048234,by simp⟩

theorem fact3x3276800x4192938 : directEndpoint [18,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (516 : ℤ) := by
  decide +kernel

theorem fact3x9568256x16771754 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([16,3,3],1245),([18,2,2],249),([18,3,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2392064x4192938,fact3x2752512x4192938,fact3x3276800x4192938,by simp⟩

theorem fact3x12713984x16771754 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2926 : ℤ) := by
  refine certified_endpoint [([16,5,1],2410),([18,3,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3178496x4192938,fact3x3276800x4192938,by simp⟩

theorem fact3x37879808x67087018 : directEndpoint [18,5,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (16618 : ℤ) := by
  refine certified_endpoint [([16,5,3],12180),([18,3,3],1512),([18,5,1],2926)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9469952x16771754,fact3x9568256x16771754,fact3x12713984x16771754,by simp⟩

theorem fact3x36992x43690 : directEndpoint [8,5,3] [2,2,2,2,2,2,2,2] = (-112 : ℤ) := by
  decide +kernel

theorem fact3x37376x43690 : directEndpoint [10,3,3] [2,2,2,2,2,2,2,2] = (-112 : ℤ) := by
  decide +kernel

theorem fact3x49664x43690 : directEndpoint [10,5,1] [2,2,2,2,2,2,2,2] = (-28 : ℤ) := by
  decide +kernel

theorem fact3x147968x174762 : directEndpoint [10,5,3] [2,2,2,2,2,2,2,2,2] = (-252 : ℤ) := by
  refine certified_endpoint [([8,5,3],-112),([10,3,3],-112),([10,5,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x36992x43690,fact3x37376x43690,fact3x49664x43690,by simp⟩

theorem fact3x51200x43690 : directEndpoint [12,3,1] [2,2,2,2,2,2,2,2] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x149504x174762 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,2,2] = (-180 : ℤ) := by
  refine certified_endpoint [([10,3,3],-112),([12,2,2],48),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37376x43690,fact3x43008x43690,fact3x51200x43690,by simp⟩

theorem fact3x198656x174762 : directEndpoint [12,5,1] [2,2,2,2,2,2,2,2,2] = (-48 : ℤ) := by
  decide +kernel

theorem fact3x591872x699050 : directEndpoint [12,5,3] [2,2,2,2,2,2,2,2,2,2] = (-480 : ℤ) := by
  refine certified_endpoint [([10,5,3],-252),([12,3,3],-180),([12,5,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147968x174762,fact3x149504x174762,fact3x198656x174762,by simp⟩

theorem fact3x172032x174762 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,2,2] = (63 : ℤ) := by
  decide +kernel

theorem fact3x204800x174762 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,2,2] = (-27 : ℤ) := by
  decide +kernel

theorem fact3x598016x699050 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,2,2] = (-270 : ℤ) := by
  refine certified_endpoint [([12,3,3],-180),([14,2,2],63),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x149504x174762,fact3x172032x174762,fact3x204800x174762,by simp⟩

theorem fact3x794624x699050 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,2,2,2] = (-75 : ℤ) := by
  refine certified_endpoint [([12,5,1],-48),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x198656x174762,fact3x204800x174762,by simp⟩

theorem fact3x2367488x2796202 : directEndpoint [14,5,3] [2,2,2,2,2,2,2,2,2,2,2] = (-825 : ℤ) := by
  refine certified_endpoint [([12,5,3],-480),([14,3,3],-270),([14,5,1],-75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x591872x699050,fact3x598016x699050,fact3x794624x699050,by simp⟩

theorem fact3x688128x699050 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,2,2] = (80 : ℤ) := by
  decide +kernel

theorem fact3x819200x699050 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,2,2] = (-35 : ℤ) := by
  decide +kernel

theorem fact3x2392064x2796202 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,2,2] = (-385 : ℤ) := by
  refine certified_endpoint [([14,3,3],-270),([16,2,2],80),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x598016x699050,fact3x688128x699050,fact3x819200x699050,by simp⟩

theorem fact3x3178496x2796202 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,2,2,2] = (-110 : ℤ) := by
  refine certified_endpoint [([14,5,1],-75),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x794624x699050,fact3x819200x699050,by simp⟩

theorem fact3x9469952x11184810 : directEndpoint [16,5,3] [2,2,2,2,2,2,2,2,2,2,2,2] = (-1320 : ℤ) := by
  refine certified_endpoint [([14,5,3],-825),([16,3,3],-385),([16,5,1],-110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2367488x2796202,fact3x2392064x2796202,fact3x3178496x2796202,by simp⟩

theorem fact3x917504x699050 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,2,2] = (-9 : ℤ) := by
  decide +kernel

theorem fact3x655360x699050 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,2,2] = (10 : ℤ) := by
  decide +kernel

theorem fact3x2752512x2796202 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,2,2] = (99 : ℤ) := by
  refine certified_endpoint [([16,2,2],80),([18,1,1],-9),([18,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x688128x699050,fact3x917504x699050,fact3x655360x699050,by simp⟩

theorem fact3x3276800x2796202 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,2,2] = (-44 : ℤ) := by
  decide +kernel

theorem fact3x9568256x11184810 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,2,2] = (-528 : ℤ) := by
  refine certified_endpoint [([16,3,3],-385),([18,2,2],99),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2392064x2796202,fact3x2752512x2796202,fact3x3276800x2796202,by simp⟩

theorem fact3x12713984x11184810 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (-154 : ℤ) := by
  refine certified_endpoint [([16,5,1],-110),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3178496x2796202,fact3x3276800x2796202,by simp⟩

theorem fact3x37879808x44739242 : directEndpoint [18,5,3] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (-2002 : ℤ) := by
  refine certified_endpoint [([16,5,3],-1320),([18,3,3],-528),([18,5,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9469952x11184810,fact3x9568256x11184810,fact3x12713984x11184810,by simp⟩

private theorem ready26 : reuseEndpoint [(([18,5,3],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-462),(([18,5,3],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),1414),(([18,5,3],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-1694),(([18,5,3],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),5558),(([18,5,3],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),16618),(([18,5,3],[2,2,2,2,2,2,2,2,2,2,2,2,2]),-2002)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37879808x65710762,fact3x37879808x66759338,fact3x37879808x61516458,fact3x37879808x67021482,fact3x37879808x67087018,fact3x37879808x44739242,by simp⟩

theorem fact3x147584x256682 : directEndpoint [8,7,3] [2,2,2,2,2,2,2,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x197120x256682 : directEndpoint [10,7,1] [2,2,2,2,2,2,2,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x590336x1026730 : directEndpoint [10,7,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([8,7,3],14),([10,5,3],0),([10,7,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147584x256682,fact3x147968x256682,fact3x197120x256682,by simp⟩

theorem fact3x788480x1026730 : directEndpoint [12,7,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (22 : ℤ) := by
  refine certified_endpoint [([10,7,1],14),([12,5,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x197120x256682,fact3x198656x256682,by simp⟩

theorem fact3x2361344x4106922 : directEndpoint [12,7,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (18 : ℤ) := by
  refine certified_endpoint [([10,7,3],28),([12,5,3],-32),([12,7,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x590336x1026730,fact3x591872x1026730,fact3x788480x1026730,by simp⟩

theorem fact3x3153920x4106922 : directEndpoint [14,7,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (27 : ℤ) := by
  refine certified_endpoint [([12,7,1],22),([14,5,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x788480x1026730,fact3x794624x1026730,by simp⟩

theorem fact3x9445376x16427690 : directEndpoint [14,7,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([12,7,3],18),([14,5,3],-105),([14,7,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2361344x4106922,fact3x2367488x4106922,fact3x3153920x4106922,by simp⟩

theorem fact3x12615680x16427690 : directEndpoint [16,7,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([14,7,1],27),([16,5,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3153920x4106922,fact3x3178496x4106922,by simp⟩

theorem fact3x37781504x65710762 : directEndpoint [16,7,3] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-275 : ℤ) := by
  refine certified_endpoint [([14,7,3],-60),([16,5,3],-240),([16,7,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9445376x16427690,fact3x9469952x16427690,fact3x12615680x16427690,by simp⟩

theorem fact3x147584x260778 : directEndpoint [8,7,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (170 : ℤ) := by
  decide +kernel

theorem fact3x197120x260778 : directEndpoint [10,7,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (126 : ℤ) := by
  decide +kernel

theorem fact3x590336x1043114 : directEndpoint [10,7,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([8,7,3],170),([10,5,3],264),([10,7,1],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x147584x260778,fact3x147968x260778,fact3x197120x260778,by simp⟩

theorem fact3x788480x1043114 : directEndpoint [12,7,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (246 : ℤ) := by
  refine certified_endpoint [([10,7,1],126),([12,5,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x197120x260778,fact3x198656x260778,by simp⟩

theorem fact3x2361344x4172458 : directEndpoint [12,7,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1270 : ℤ) := by
  refine certified_endpoint [([10,7,3],560),([12,5,3],464),([12,7,1],246)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x590336x1043114,fact3x591872x1043114,fact3x788480x1043114,by simp⟩

theorem fact3x3153920x4172458 : directEndpoint [14,7,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (411 : ℤ) := by
  refine certified_endpoint [([12,7,1],246),([14,5,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x788480x1043114,fact3x794624x1043114,by simp⟩

theorem fact3x9445376x16689834 : directEndpoint [14,7,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (2406 : ℤ) := by
  refine certified_endpoint [([12,7,3],1270),([14,5,3],725),([14,7,1],411)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2361344x4172458,fact3x2367488x4172458,fact3x3153920x4172458,by simp⟩

theorem fact3x12615680x16689834 : directEndpoint [16,7,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (625 : ℤ) := by
  refine certified_endpoint [([14,7,1],411),([16,5,1],214)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x3153920x4172458,fact3x3178496x4172458,by simp⟩

theorem fact3x37781504x66759338 : directEndpoint [16,7,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (4075 : ℤ) := by
  refine certified_endpoint [([14,7,3],2406),([16,5,3],1044),([16,7,1],625)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x9445376x16689834,fact3x9469952x16689834,fact3x12615680x16689834,by simp⟩

private theorem ready27 : reuseEndpoint [(([16,7,3],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-275),(([16,7,3],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),4075)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x37781504x65710762,fact3x37781504x66759338,by simp⟩

theorem fact3x34944x64170 : directEndpoint [8,4,4] [2,2,2,2,2,2,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x139776x256682 : directEndpoint [10,4,4] [2,2,2,2,2,2,2,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([8,4,4],36),([10,3,3],-16),([10,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34944x64170,fact3x37376x64170,fact3x41472x64170,by simp⟩

theorem fact3x559104x1026730 : directEndpoint [12,4,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([10,4,4],112),([12,3,3],-40),([12,4,2],108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139776x256682,fact3x149504x256682,fact3x165888x256682,by simp⟩

theorem fact3x2236416x4106922 : directEndpoint [14,4,4] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (513 : ℤ) := by
  refine certified_endpoint [([12,4,4],260),([14,3,3],-78),([14,4,2],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x559104x1026730,fact3x598016x1026730,fact3x663552x1026730,by simp⟩

theorem fact3x8945664x16427690 : directEndpoint [16,4,4] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (910 : ℤ) := by
  refine certified_endpoint [([14,4,4],513),([16,3,3],-133),([16,4,2],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2236416x4106922,fact3x2392064x4106922,fact3x2654208x4106922,by simp⟩

theorem fact3x2228224x4106922 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (51 : ℤ) := by
  decide +kernel

theorem fact3x10616832x16427690 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([16,4,2],264),([18,2,2],63),([18,4],51)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2654208x4106922,fact3x2752512x4106922,fact3x2228224x4106922,by simp⟩

theorem fact3x35782656x65710762 : directEndpoint [18,4,4] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (1496 : ℤ) := by
  refine certified_endpoint [([16,4,4],910),([18,3,3],-208),([18,4,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8945664x16427690,fact3x9568256x16427690,fact3x10616832x16427690,by simp⟩

theorem fact3x34944x65194 : directEndpoint [8,4,4] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x139776x260778 : directEndpoint [10,4,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([8,4,4],30),([10,3,3],60),([10,4,2],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34944x65194,fact3x37376x65194,fact3x41472x65194,by simp⟩

theorem fact3x559104x1043114 : directEndpoint [12,4,4] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([10,4,4],80),([12,3,3],80),([12,4,2],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139776x260778,fact3x149504x260778,fact3x165888x260778,by simp⟩

theorem fact3x2236416x4172458 : directEndpoint [14,4,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (357 : ℤ) := by
  refine certified_endpoint [([12,4,4],180),([14,3,3],96),([14,4,2],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x559104x1043114,fact3x598016x1043114,fact3x663552x1043114,by simp⟩

theorem fact3x8945664x16689834 : directEndpoint [16,4,4] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (644 : ℤ) := by
  refine certified_endpoint [([14,4,4],357),([16,3,3],105),([16,4,2],392)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2236416x4172458,fact3x2392064x4172458,fact3x2654208x4172458,by simp⟩

theorem fact3x2228224x4172458 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (95 : ℤ) := by
  decide +kernel

theorem fact3x10616832x16689834 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([16,4,2],392),([18,2,2],53),([18,4],95)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2654208x4172458,fact3x2752512x4172458,fact3x2228224x4172458,by simp⟩

theorem fact3x35782656x66759338 : directEndpoint [18,4,4] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1080 : ℤ) := by
  refine certified_endpoint [([16,4,4],644),([18,3,3],104),([18,4,2],540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8945664x16689834,fact3x9568256x16689834,fact3x10616832x16689834,by simp⟩

theorem fact3x34944x60074 : directEndpoint [8,4,4] [2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  decide +kernel

theorem fact3x139776x240298 : directEndpoint [10,4,4] [2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([8,4,4],126),([10,3,3],-84),([10,4,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34944x60074,fact3x37376x60074,fact3x41472x60074,by simp⟩

theorem fact3x559104x961194 : directEndpoint [12,4,4] [2,2,2,2,2,2,2,2,2,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([10,4,4],280),([12,3,3],-140),([12,4,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139776x240298,fact3x149504x240298,fact3x165888x240298,by simp⟩

theorem fact3x2236416x3844778 : directEndpoint [14,4,4] [2,2,2,2,2,2,2,2,2,2,1,1] = (945 : ℤ) := by
  refine certified_endpoint [([12,4,4],540),([14,3,3],-216),([14,4,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x559104x961194,fact3x598016x961194,fact3x663552x961194,by simp⟩

theorem fact3x8945664x15379114 : directEndpoint [16,4,4] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (1540 : ℤ) := by
  refine certified_endpoint [([14,4,4],945),([16,3,3],-315),([16,4,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2236416x3844778,fact3x2392064x3844778,fact3x2654208x3844778,by simp⟩

theorem fact3x2228224x3844778 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact3x10616832x15379114 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([16,4,2],280),([18,2,2],81),([18,4],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2654208x3844778,fact3x2752512x3844778,fact3x2228224x3844778,by simp⟩

theorem fact3x35782656x61516458 : directEndpoint [18,4,4] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (2376 : ℤ) := by
  refine certified_endpoint [([16,4,4],1540),([18,3,3],-440),([18,4,2],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8945664x15379114,fact3x9568256x15379114,fact3x10616832x15379114,by simp⟩

theorem fact3x34944x65450 : directEndpoint [8,4,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (204 : ℤ) := by
  decide +kernel

theorem fact3x139776x261802 : directEndpoint [10,4,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([8,4,4],204),([10,3,3],176),([10,4,2],364)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34944x65450,fact3x37376x65450,fact3x41472x65450,by simp⟩

theorem fact3x559104x1047210 : directEndpoint [12,4,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([10,4,4],392),([12,3,3],260),([12,4,2],528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139776x261802,fact3x149504x261802,fact3x165888x261802,by simp⟩

theorem fact3x2236416x4188842 : directEndpoint [14,4,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1029 : ℤ) := by
  refine certified_endpoint [([12,4,4],660),([14,3,3],354),([14,4,2],723)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x559104x1047210,fact3x598016x1047210,fact3x663552x1047210,by simp⟩

theorem fact3x8945664x16755370 : directEndpoint [16,4,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1526 : ℤ) := by
  refine certified_endpoint [([14,4,4],1029),([16,3,3],455),([16,4,2],952)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2236416x4188842,fact3x2392064x4188842,fact3x2654208x4188842,by simp⟩

theorem fact3x2228224x4188842 : directEndpoint [18,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (175 : ℤ) := by
  decide +kernel

theorem fact3x10616832x16755370 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1218 : ℤ) := by
  refine certified_endpoint [([16,4,2],952),([18,2,2],91),([18,4],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2654208x4188842,fact3x2752512x4188842,fact3x2228224x4188842,by simp⟩

theorem fact3x35782656x67021482 : directEndpoint [18,4,4] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2184 : ℤ) := by
  refine certified_endpoint [([16,4,4],1526),([18,3,3],560),([18,4,2],1218)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8945664x16755370,fact3x9568256x16755370,fact3x10616832x16755370,by simp⟩

theorem fact3x34944x65514 : directEndpoint [8,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (798 : ℤ) := by
  decide +kernel

theorem fact3x139776x262058 : directEndpoint [10,4,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([8,4,4],798),([10,3,3],588),([10,4,2],1302)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34944x65514,fact3x37376x65514,fact3x41472x65514,by simp⟩

theorem fact3x559104x1048234 : directEndpoint [12,4,4] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2460 : ℤ) := by
  refine certified_endpoint [([10,4,4],1512),([12,3,3],780),([12,4,2],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139776x262058,fact3x149504x262058,fact3x165888x262058,by simp⟩

theorem fact3x139264x262058 : directEndpoint [14,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (236 : ℤ) := by
  decide +kernel

theorem fact3x663552x1048234 : directEndpoint [14,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2197 : ℤ) := by
  refine certified_endpoint [([12,4,2],1728),([14,2,2],233),([14,4],236)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x165888x262058,fact3x172032x262058,fact3x139264x262058,by simp⟩

theorem fact3x2236416x4192938 : directEndpoint [14,4,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3657 : ℤ) := by
  refine certified_endpoint [([12,4,4],2460),([14,3,3],1000),([14,4,2],2197)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x559104x1048234,fact3x598016x1048234,fact3x663552x1048234,by simp⟩

theorem fact3x557056x1048234 : directEndpoint [16,4] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (275 : ℤ) := by
  decide +kernel

theorem fact3x2654208x4192938 : directEndpoint [16,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2712 : ℤ) := by
  refine certified_endpoint [([14,4,2],2197),([16,2,2],240),([16,4],275)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x663552x1048234,fact3x688128x1048234,fact3x557056x1048234,by simp⟩

theorem fact3x8945664x16771754 : directEndpoint [16,4,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5124 : ℤ) := by
  refine certified_endpoint [([14,4,4],3657),([16,3,3],1245),([16,4,2],2712)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2236416x4192938,fact3x2392064x4192938,fact3x2654208x4192938,by simp⟩

theorem fact3x2228224x4192938 : directEndpoint [18,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (315 : ℤ) := by
  decide +kernel

theorem fact3x10616832x16771754 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3276 : ℤ) := by
  refine certified_endpoint [([16,4,2],2712),([18,2,2],249),([18,4],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2654208x4192938,fact3x2752512x4192938,fact3x2228224x4192938,by simp⟩

theorem fact3x35782656x67087018 : directEndpoint [18,4,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (6888 : ℤ) := by
  refine certified_endpoint [([16,4,4],5124),([18,3,3],1512),([18,4,2],3276)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8945664x16771754,fact3x9568256x16771754,fact3x10616832x16771754,by simp⟩

theorem fact3x34944x43690 : directEndpoint [8,4,4] [2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  decide +kernel

theorem fact3x139776x174762 : directEndpoint [10,4,4] [2,2,2,2,2,2,2,2,2] = (504 : ℤ) := by
  refine certified_endpoint [([8,4,4],252),([10,3,3],-112),([10,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34944x43690,fact3x37376x43690,fact3x41472x43690,by simp⟩

theorem fact3x559104x699050 : directEndpoint [12,4,4] [2,2,2,2,2,2,2,2,2,2] = (900 : ℤ) := by
  refine certified_endpoint [([10,4,4],504),([12,3,3],-180),([12,4,2],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139776x174762,fact3x149504x174762,fact3x165888x174762,by simp⟩

theorem fact3x139264x174762 : directEndpoint [14,4] [2,2,2,2,2,2,2,2,2] = (36 : ℤ) := by
  decide +kernel

theorem fact3x663552x699050 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,2,2] = (315 : ℤ) := by
  refine certified_endpoint [([12,4,2],216),([14,2,2],63),([14,4],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x165888x174762,fact3x172032x174762,fact3x139264x174762,by simp⟩

theorem fact3x2236416x2796202 : directEndpoint [14,4,4] [2,2,2,2,2,2,2,2,2,2,2] = (1485 : ℤ) := by
  refine certified_endpoint [([12,4,4],900),([14,3,3],-270),([14,4,2],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x559104x699050,fact3x598016x699050,fact3x663552x699050,by simp⟩

theorem fact3x557056x699050 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,2,2] = (45 : ℤ) := by
  decide +kernel

theorem fact3x2654208x2796202 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,2,2] = (440 : ℤ) := by
  refine certified_endpoint [([14,4,2],315),([16,2,2],80),([16,4],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x663552x699050,fact3x688128x699050,fact3x557056x699050,by simp⟩

theorem fact3x8945664x11184810 : directEndpoint [16,4,4] [2,2,2,2,2,2,2,2,2,2,2,2] = (2310 : ℤ) := by
  refine certified_endpoint [([14,4,4],1485),([16,3,3],-385),([16,4,2],440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2236416x2796202,fact3x2392064x2796202,fact3x2654208x2796202,by simp⟩

theorem fact3x2228224x2796202 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,2,2] = (55 : ℤ) := by
  decide +kernel

theorem fact3x10616832x11184810 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,2,2] = (594 : ℤ) := by
  refine certified_endpoint [([16,4,2],440),([18,2,2],99),([18,4],55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2654208x2796202,fact3x2752512x2796202,fact3x2228224x2796202,by simp⟩

theorem fact3x35782656x44739242 : directEndpoint [18,4,4] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (3432 : ℤ) := by
  refine certified_endpoint [([16,4,4],2310),([18,3,3],-528),([18,4,2],594)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8945664x11184810,fact3x9568256x11184810,fact3x10616832x11184810,by simp⟩

theorem fact3x17472x31402 : directEndpoint [7,4,4] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact3x18688x31402 : directEndpoint [9,3,3] [2,2,2,2,2,2,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact3x20736x31402 : directEndpoint [9,4,2] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact3x69888x125610 : directEndpoint [9,4,4] [2,2,2,2,2,2,2,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([7,4,4],45),([9,3,3],-36),([9,4,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x17472x31402,fact3x18688x31402,fact3x20736x31402,by simp⟩

theorem fact3x21504x31402 : directEndpoint [11,2,2] [2,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  decide +kernel

theorem fact3x25600x31402 : directEndpoint [11,3,1] [2,2,2,2,2,2,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact3x74752x125610 : directEndpoint [11,3,3] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([9,3,3],-36),([11,2,2],25),([11,3,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x18688x31402,fact3x21504x31402,fact3x25600x31402,by simp⟩

theorem fact3x17408x31402 : directEndpoint [11,4] [2,2,2,2,2,2,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x82944x125610 : directEndpoint [11,4,2] [2,2,2,2,2,2,2,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([9,4,2],45),([11,2,2],25),([11,4],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x20736x31402,fact3x21504x31402,fact3x17408x31402,by simp⟩

theorem fact3x279552x502442 : directEndpoint [11,4,4] [2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([9,4,4],126),([11,3,3],-70),([11,4,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x69888x125610,fact3x74752x125610,fact3x82944x125610,by simp⟩

theorem fact3x86016x125610 : directEndpoint [13,2,2] [2,2,2,2,2,2,2,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x102400x125610 : directEndpoint [13,3,1] [2,2,2,2,2,2,2,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact3x299008x502442 : directEndpoint [13,3,3] [2,2,2,2,2,2,2,2,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([11,3,3],-70),([13,2,2],36),([13,3,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x74752x125610,fact3x86016x125610,fact3x102400x125610,by simp⟩

theorem fact3x69632x125610 : directEndpoint [13,4] [2,2,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x331776x502442 : directEndpoint [13,4,2] [2,2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([11,4,2],84),([13,2,2],36),([13,4],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x82944x125610,fact3x86016x125610,fact3x69632x125610,by simp⟩

theorem fact3x1118208x2009770 : directEndpoint [13,4,4] [2,2,2,2,2,2,2,2,2,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([11,4,4],280),([13,3,3],-120),([13,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x279552x502442,fact3x299008x502442,fact3x331776x502442,by simp⟩

theorem fact3x344064x502442 : directEndpoint [15,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact3x409600x502442 : directEndpoint [15,3,1] [2,2,2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x1196032x2009770 : directEndpoint [15,3,3] [2,2,2,2,2,2,2,2,2,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([13,3,3],-120),([15,2,2],49),([15,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x299008x502442,fact3x344064x502442,fact3x409600x502442,by simp⟩

theorem fact3x278528x502442 : directEndpoint [15,4] [2,2,2,2,2,2,2,2,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact3x1327104x2009770 : directEndpoint [15,4,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([13,4,2],140),([15,2,2],49),([15,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x331776x502442,fact3x344064x502442,fact3x278528x502442,by simp⟩

theorem fact3x4472832x8039082 : directEndpoint [15,4,4] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (945 : ℤ) := by
  refine certified_endpoint [([13,4,4],540),([15,3,3],-189),([15,4,2],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1118208x2009770,fact3x1196032x2009770,fact3x1327104x2009770,by simp⟩

theorem fact3x1343488x2009770 : directEndpoint [16,3,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x1179648x2009770 : directEndpoint [18,3] [2,2,2,2,2,2,2,2,2,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x5373952x8039082 : directEndpoint [18,3,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([16,3,2],56),([18,3],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1343488x2009770,fact3x1179648x2009770,by simp⟩

theorem fact3x6422528x8039082 : directEndpoint [18,4,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact3x35782656x64312660 : directEndpoint [18,4,4] [3,2,2,2,2,2,2,2,2,2,2,1,1,1] = (864 : ℤ) := by
  refine certified_endpoint [([15,4,4],945),([18,3,2],72),([18,4,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4472832x8039082,fact3x5373952x8039082,fact3x6422528x8039082,by simp⟩

theorem fact3x17472x32426 : directEndpoint [7,4,4] [2,2,2,2,2,1,1,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem fact3x18688x32426 : directEndpoint [9,3,3] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x20736x32426 : directEndpoint [9,4,2] [2,2,2,2,2,1,1,1,1,1] = (51 : ℤ) := by
  decide +kernel

theorem fact3x69888x129706 : directEndpoint [9,4,4] [2,2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([7,4,4],5),([9,3,3],20),([9,4,2],51)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x17472x32426,fact3x18688x32426,fact3x20736x32426,by simp⟩

theorem fact3x21504x32426 : directEndpoint [11,2,2] [2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x25600x32426 : directEndpoint [11,3,1] [2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x74752x129706 : directEndpoint [11,3,3] [2,2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([9,3,3],20),([11,2,2],15),([11,3,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x18688x32426,fact3x21504x32426,fact3x25600x32426,by simp⟩

theorem fact3x17408x32426 : directEndpoint [11,4] [2,2,2,2,2,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x82944x129706 : directEndpoint [11,4,2] [2,2,2,2,2,2,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([9,4,2],51),([11,2,2],15),([11,4],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x20736x32426,fact3x21504x32426,fact3x17408x32426,by simp⟩

theorem fact3x279552x518826 : directEndpoint [11,4,4] [2,2,2,2,2,2,2,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([9,4,4],36),([11,3,3],20),([11,4,2],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x69888x129706,fact3x74752x129706,fact3x82944x129706,by simp⟩

theorem fact3x86016x129706 : directEndpoint [13,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x102400x129706 : directEndpoint [13,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x299008x518826 : directEndpoint [13,3,3] [2,2,2,2,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([11,3,3],20),([13,2,2],24),([13,3,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x74752x129706,fact3x86016x129706,fact3x102400x129706,by simp⟩

theorem fact3x69632x129706 : directEndpoint [13,4] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact3x331776x518826 : directEndpoint [13,4,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([11,4,2],96),([13,2,2],24),([13,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x82944x129706,fact3x86016x129706,fact3x69632x129706,by simp⟩

theorem fact3x1118208x2075306 : directEndpoint [13,4,4] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([11,4,4],112),([13,3,3],12),([13,4,2],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x279552x518826,fact3x299008x518826,fact3x331776x518826,by simp⟩

theorem fact3x344064x518826 : directEndpoint [15,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact3x409600x518826 : directEndpoint [15,3,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x1196032x2075306 : directEndpoint [15,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-7 : ℤ) := by
  refine certified_endpoint [([13,3,3],12),([15,2,2],35),([15,3,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x299008x518826,fact3x344064x518826,fact3x409600x518826,by simp⟩

theorem fact3x278528x518826 : directEndpoint [15,4] [2,2,2,2,2,2,2,1,1,1,1,1] = (51 : ℤ) := by
  decide +kernel

theorem fact3x1327104x2075306 : directEndpoint [15,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (246 : ℤ) := by
  refine certified_endpoint [([13,4,2],160),([15,2,2],35),([15,4],51)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x331776x518826,fact3x344064x518826,fact3x278528x518826,by simp⟩

theorem fact3x4472832x8301226 : directEndpoint [15,4,4] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (513 : ℤ) := by
  refine certified_endpoint [([13,4,4],260),([15,3,3],-7),([15,4,2],246)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1118208x2075306,fact3x1196032x2075306,fact3x1327104x2075306,by simp⟩

theorem fact3x1343488x2075306 : directEndpoint [16,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (112 : ℤ) := by
  decide +kernel

theorem fact3x1179648x2075306 : directEndpoint [18,3] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact3x5373952x8301226 : directEndpoint [18,3,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([16,3,2],112),([18,3],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1343488x2075306,fact3x1179648x2075306,by simp⟩

theorem fact3x6422528x8301226 : directEndpoint [18,4,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (39 : ℤ) := by
  decide +kernel

theorem fact3x35782656x66409812 : directEndpoint [18,4,4] [3,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (408 : ℤ) := by
  refine certified_endpoint [([15,4,4],513),([18,3,2],144),([18,4,1],39)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4472832x8301226,fact3x5373952x8301226,fact3x6422528x8301226,by simp⟩

theorem fact3x17472x32682 : directEndpoint [7,4,4] [2,2,2,2,1,1,1,1,1,1,1] = (57 : ℤ) := by
  decide +kernel

theorem fact3x18688x32682 : directEndpoint [9,3,3] [2,2,2,2,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem fact3x20736x32682 : directEndpoint [9,4,2] [2,2,2,2,1,1,1,1,1,1,1] = (153 : ℤ) := by
  decide +kernel

theorem fact3x69888x130730 : directEndpoint [9,4,4] [2,2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([7,4,4],57),([9,3,3],84),([9,4,2],153)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x17472x32682,fact3x18688x32682,fact3x20736x32682,by simp⟩

theorem fact3x21504x32682 : directEndpoint [11,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem fact3x25600x32682 : directEndpoint [11,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem fact3x74752x130730 : directEndpoint [11,3,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (130 : ℤ) := by
  refine certified_endpoint [([9,3,3],84),([11,2,2],29),([11,3,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x18688x32682,fact3x21504x32682,fact3x25600x32682,by simp⟩

theorem fact3x17408x32682 : directEndpoint [11,4] [2,2,2,2,1,1,1,1,1,1,1] = (62 : ℤ) := by
  decide +kernel

theorem fact3x82944x130730 : directEndpoint [11,4,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (244 : ℤ) := by
  refine certified_endpoint [([9,4,2],153),([11,2,2],29),([11,4],62)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x20736x32682,fact3x21504x32682,fact3x17408x32682,by simp⟩

theorem fact3x279552x522922 : directEndpoint [11,4,4] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([9,4,4],126),([11,3,3],130),([11,4,2],244)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x69888x130730,fact3x74752x130730,fact3x82944x130730,by simp⟩

theorem fact3x86016x130730 : directEndpoint [13,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x102400x130730 : directEndpoint [13,3,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (86 : ℤ) := by
  decide +kernel

theorem fact3x299008x522922 : directEndpoint [13,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([11,3,3],130),([13,2,2],36),([13,3,1],86)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x74752x130730,fact3x86016x130730,fact3x102400x130730,by simp⟩

theorem fact3x69632x130730 : directEndpoint [13,4] [2,2,2,2,2,1,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact3x331776x522922 : directEndpoint [13,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([11,4,2],244),([13,2,2],36),([13,4],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x82944x130730,fact3x86016x130730,fact3x69632x130730,by simp⟩

theorem fact3x1118208x2091690 : directEndpoint [13,4,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([11,4,4],240),([13,3,3],180),([13,4,2],360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x279552x522922,fact3x299008x522922,fact3x331776x522922,by simp⟩

theorem fact3x344064x522922 : directEndpoint [15,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact3x409600x522922 : directEndpoint [15,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem fact3x1196032x2091690 : directEndpoint [15,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (231 : ℤ) := by
  refine certified_endpoint [([13,3,3],180),([15,2,2],45),([15,3,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x299008x522922,fact3x344064x522922,fact3x409600x522922,by simp⟩

theorem fact3x278528x522922 : directEndpoint [15,4] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (99 : ℤ) := by
  decide +kernel

theorem fact3x1327104x2091690 : directEndpoint [15,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([13,4,2],360),([15,2,2],45),([15,4],99)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x331776x522922,fact3x344064x522922,fact3x278528x522922,by simp⟩

theorem fact3x4472832x8366762 : directEndpoint [15,4,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (693 : ℤ) := by
  refine certified_endpoint [([13,4,4],420),([15,3,3],231),([15,4,2],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1118208x2091690,fact3x1196032x2091690,fact3x1327104x2091690,by simp⟩

theorem fact3x1343488x2091690 : directEndpoint [16,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (224 : ℤ) := by
  decide +kernel

theorem fact3x1179648x2091690 : directEndpoint [18,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x5373952x8366762 : directEndpoint [18,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([16,3,2],224),([18,3],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1343488x2091690,fact3x1179648x2091690,by simp⟩

theorem fact3x6422528x8366762 : directEndpoint [18,4,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (259 : ℤ) := by
  decide +kernel

theorem fact3x35782656x66934100 : directEndpoint [18,4,4] [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (672 : ℤ) := by
  refine certified_endpoint [([15,4,4],693),([18,3,2],280),([18,4,1],259)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4472832x8366762,fact3x5373952x8366762,fact3x6422528x8366762,by simp⟩

theorem fact3x34848x64170 : directEndpoint [6,6,4] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x139392x256682 : directEndpoint [8,6,4] [2,2,2,2,2,2,2,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([6,6,4],0),([8,4,4],36),([8,6,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34848x64170,fact3x34944x64170,fact3x41088x64170,by simp⟩

theorem fact3x557568x1026730 : directEndpoint [10,6,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([8,6,4],84),([10,4,4],112),([10,6,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x139392x256682,fact3x139776x256682,fact3x164352x256682,by simp⟩

theorem fact3x2230272x4106922 : directEndpoint [12,6,4] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (900 : ℤ) := by
  refine certified_endpoint [([10,6,4],336),([12,4,4],260),([12,6,2],304)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x557568x1026730,fact3x559104x1026730,fact3x657408x1026730,by simp⟩

theorem fact3x8921088x16427690 : directEndpoint [14,6,4] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (1980 : ℤ) := by
  refine certified_endpoint [([12,6,4],900),([14,4,4],513),([14,6,2],567)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2230272x4106922,fact3x2236416x4106922,fact3x2629632x4106922,by simp⟩

theorem fact3x35684352x65710762 : directEndpoint [16,6,4] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (3850 : ℤ) := by
  refine certified_endpoint [([14,6,4],1980),([16,4,4],910),([16,6,2],960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8921088x16427690,fact3x8945664x16427690,fact3x10518528x16427690,by simp⟩

private theorem ready28 : reuseEndpoint [(([18,4,4],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),1496),(([18,4,4],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),1080),(([18,4,4],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),2376),(([18,4,4],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),2184),(([18,4,4],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),6888),(([18,4,4],[2,2,2,2,2,2,2,2,2,2,2,2,2]),3432),(([18,4,4],[3,2,2,2,2,2,2,2,2,2,2,1,1,1]),864),(([18,4,4],[3,2,2,2,2,2,2,2,2,2,1,1,1,1,1]),408),(([18,4,4],[3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]),672),(([16,6,4],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),3850)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x35782656x65710762,fact3x35782656x66759338,fact3x35782656x61516458,fact3x35782656x67021482,fact3x35782656x67087018,fact3x35782656x44739242,fact3x35782656x64312660,fact3x35782656x66409812,fact3x35782656x66934100,fact3x35684352x65710762,by simp⟩

theorem fact3x33824x64170 : directEndpoint [6,5,5] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x135296x256682 : directEndpoint [8,5,5] [2,2,2,2,2,2,2,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([6,5,5],0),([8,4,4],36),([8,5,3],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x33824x64170,fact3x34944x64170,fact3x36992x64170,by simp⟩

theorem fact3x541184x1026730 : directEndpoint [10,5,5] [2,2,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([8,5,5],-28),([10,4,4],112),([10,5,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x135296x256682,fact3x139776x256682,fact3x147968x256682,by simp⟩

theorem fact3x2164736x4106922 : directEndpoint [12,5,5] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([10,5,5],-140),([12,4,4],260),([12,5,3],-32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x541184x1026730,fact3x559104x1026730,fact3x591872x1026730,by simp⟩

theorem fact3x8658944x16427690 : directEndpoint [14,5,5] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1050 : ℤ) := by
  refine certified_endpoint [([12,5,5],-432),([14,4,4],513),([14,5,3],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2164736x4106922,fact3x2236416x4106922,fact3x2367488x4106922,by simp⟩

theorem fact3x34635776x65710762 : directEndpoint [16,5,5] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-2200 : ℤ) := by
  refine certified_endpoint [([14,5,5],-1050),([16,4,4],910),([16,5,3],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8658944x16427690,fact3x8945664x16427690,fact3x9469952x16427690,by simp⟩

theorem fact3x33824x65194 : directEndpoint [6,5,5] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x135296x260778 : directEndpoint [8,5,5] [2,2,2,2,2,2,1,1,1,1,1,1] = (124 : ℤ) := by
  refine certified_endpoint [([6,5,5],30),([8,4,4],30),([8,5,3],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x33824x65194,fact3x34944x65194,fact3x36992x65194,by simp⟩

theorem fact3x541184x1043114 : directEndpoint [10,5,5] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (308 : ℤ) := by
  refine certified_endpoint [([8,5,5],124),([10,4,4],80),([10,5,3],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x135296x260778,fact3x139776x260778,fact3x147968x260778,by simp⟩

theorem fact3x2164736x4172458 : directEndpoint [12,5,5] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (592 : ℤ) := by
  refine certified_endpoint [([10,5,5],308),([12,4,4],180),([12,5,3],464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x541184x1043114,fact3x559104x1043114,fact3x591872x1043114,by simp⟩

theorem fact3x8658944x16689834 : directEndpoint [14,5,5] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([12,5,5],592),([14,4,4],357),([14,5,3],725)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2164736x4172458,fact3x2236416x4172458,fact3x2367488x4172458,by simp⟩

theorem fact3x34635776x66759338 : directEndpoint [16,5,5] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1360 : ℤ) := by
  refine certified_endpoint [([14,5,5],960),([16,4,4],644),([16,5,3],1044)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8658944x16689834,fact3x8945664x16689834,fact3x9469952x16689834,by simp⟩

theorem fact3x33824x60074 : directEndpoint [6,5,5] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  decide +kernel

theorem fact3x135296x240298 : directEndpoint [8,5,5] [2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([6,5,5],-70),([8,4,4],126),([8,5,3],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x33824x60074,fact3x34944x60074,fact3x36992x60074,by simp⟩

theorem fact3x541184x961194 : directEndpoint [10,5,5] [2,2,2,2,2,2,2,2,2,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([8,5,5],-280),([10,4,4],280),([10,5,3],-196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x135296x240298,fact3x139776x240298,fact3x147968x240298,by simp⟩

theorem fact3x2164736x3844778 : directEndpoint [12,5,5] [2,2,2,2,2,2,2,2,2,2,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([10,5,5],-756),([12,4,4],540),([12,5,3],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x541184x961194,fact3x559104x961194,fact3x591872x961194,by simp⟩

theorem fact3x8658944x15379114 : directEndpoint [14,5,5] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-3300 : ℤ) := by
  refine certified_endpoint [([12,5,5],-1680),([14,4,4],945),([14,5,3],-675)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2164736x3844778,fact3x2236416x3844778,fact3x2367488x3844778,by simp⟩

theorem fact3x34635776x61516458 : directEndpoint [16,5,5] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-5940 : ℤ) := by
  refine certified_endpoint [([14,5,5],-3300),([16,4,4],1540),([16,5,3],-1100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8658944x15379114,fact3x8945664x15379114,fact3x9469952x15379114,by simp⟩

theorem fact3x33824x65450 : directEndpoint [6,5,5] [2,2,2,2,1,1,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact3x135296x261802 : directEndpoint [8,5,5] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (304 : ℤ) := by
  refine certified_endpoint [([6,5,5],60),([8,4,4],204),([8,5,3],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x33824x65450,fact3x34944x65450,fact3x36992x65450,by simp⟩

theorem fact3x541184x1047210 : directEndpoint [10,5,5] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (868 : ℤ) := by
  refine certified_endpoint [([8,5,5],304),([10,4,4],392),([10,5,3],956)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x135296x261802,fact3x139776x261802,fact3x147968x261802,by simp⟩

theorem fact3x2164736x4188842 : directEndpoint [12,5,5] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1904 : ℤ) := by
  refine certified_endpoint [([10,5,5],868),([12,4,4],660),([12,5,3],1696)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x541184x1047210,fact3x559104x1047210,fact3x591872x1047210,by simp⟩

theorem fact3x8658944x16755370 : directEndpoint [14,5,5] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3570 : ℤ) := by
  refine certified_endpoint [([12,5,5],1904),([14,4,4],1029),([14,5,3],2695)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x2164736x4188842,fact3x2236416x4188842,fact3x2367488x4188842,by simp⟩

theorem fact3x34635776x67021482 : directEndpoint [16,5,5] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (6020 : ℤ) := by
  refine certified_endpoint [([14,5,5],3570),([16,4,4],1526),([16,5,3],3976)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x8658944x16755370,fact3x8945664x16755370,fact3x9469952x16755370,by simp⟩

private theorem ready29 : reuseEndpoint [(([16,5,5],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-2200),(([16,5,5],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),1360),(([16,5,5],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-5940),(([16,5,5],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),6020)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x34635776x65710762,fact3x34635776x66759338,fact3x34635776x61516458,fact3x34635776x67021482,by simp⟩
def rows22 : List (List ℕ) := [[3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src22 : rows22.all sourceCheck = true := by
  simp only [rows22,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67103396⟩
theorem norm22 : (rows22.map (sourceTerm 26 X)).sum = (1211275332409510368000000 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 26 X true)).sum = (12805034864313347096518677600000000 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 26 X false)).sum = (11309238708482970163941832800000000 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,2,1,1]]
theorem src23 : rows23.all sourceCheck = true := by
  simp only [rows23,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67021476,by decide +kernel,pass65710756,by decide +kernel⟩
theorem norm23 : (rows23.map (sourceTerm 26 X)).sum = (753035361713723088000000 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 26 X true)).sum = (20771282459414575684504949040000000 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 26 X false)).sum = (19841363910660614010961512240000000 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by
  unfold targetCheck
  rw [←ready23]
  decide +kernel

def rows24 : List (List ℕ) := [[3,3,2,2,2,2,2,2,2,2,2,2]]
theorem src24 : rows24.all sourceCheck = true := by
  simp only [rows24,List.all_cons,List.all_nil,Bool.and_true]
  exact pass44739236
theorem norm24 : (rows24.map (sourceTerm 26 X)).sum = (957248341161512400000000 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 26 X true)).sum = (1317698101381059331878344400000000 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 26 X false)).sum = (135598251270091102797704400000000 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by
  unfold targetCheck
  rw [←ready24]
  decide +kernel

def rows25 : List (List ℕ) := [[3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem norm25 : (rows25.map (sourceTerm 26 X)).sum = (593366092938005587200000 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 26 X true)).sum = (50304850151470931943357229730131200000 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 26 X false)).sum = (50304872005239073424973087200083200000 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src26 : rows26.all sourceCheck = true := by
  simp only [rows26,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67106084⟩
theorem norm26 : (rows26.map (sourceTerm 26 X)).sum = (1649701312340609848320000 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 26 X true)).sum = (54429536389395358943372530990080000 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 26 X false)).sum = (54490295152681073578583732321280000 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by
  unfold targetCheck
  rw [←ready26]
  decide +kernel

def rows27 : List (List ℕ) := [[3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,2,1,1,1,1,1],[3,3,3,2,2,2,2,2,2,2,1,1,1],[3,3,3,2,2,2,2,2,2,2,2,1]]
theorem src27 : rows27.all sourceCheck = true := by
  simp only [rows27,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67065124,by decide +kernel,pass66409764,by decide +kernel,pass55924004⟩
theorem norm27 : (rows27.map (sourceTerm 26 X)).sum = (736474893057256953600000 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 26 X true)).sum = (119148557016363973040207865600000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 26 X false)).sum = (146273045163645635802408441600000 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by
  unfold targetCheck
  rw [←ready27]
  decide +kernel

def rows28 : List (List ℕ) := [[3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,2,1,1,1,1]]
theorem src28 : rows28.all sourceCheck = true := by
  simp only [rows28,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass67086628,by decide +kernel,pass66758948,by decide +kernel⟩
theorem norm28 : (rows28.map (sourceTerm 26 X)).sum = (193681286971042590720000 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 26 X true)).sum = (7285558137580542030373089607680000 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 26 X false)).sum = (7285375903632356124283651522560000 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by
  unfold targetCheck
  rw [←ready28]
  decide +kernel

def rows29 : List (List ℕ) := [[3,3,3,3,2,2,2,2,2,2,1,1],[3,3,3,3,2,2,2,2,2,2,2],[3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,2,1,1,1,1,1],[3,3,3,3,3,2,2,2,2,1,1,1],[3,3,3,3,3,2,2,2,2,2,1],[3,3,3,3,3,3,1,1,1,1,1,1,1,1],[3,3,3,3,3,3,2,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by
  simp only [rows29,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass61516068,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm29 : (rows29.map (sourceTerm 26 X)).sum = (2109922946838791884800000 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 26 X true)).sum = (575578393176935321211425587200000 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 26 X false)).sum = (575471883421942902369489715200000 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by
  unfold targetCheck
  rw [←ready29]
  decide +kernel

def rows30 : List (List ℕ) := [[3,3,3,3,3,3,2,2,1,1,1,1],[3,3,3,3,3,3,2,2,2,1,1],[3,3,3,3,3,3,2,2,2,2],[3,3,3,3,3,3,3,1,1,1,1,1],[3,3,3,3,3,3,3,2,1,1,1],[3,3,3,3,3,3,3,2,2,1],[3,3,3,3,3,3,3,3,1,1],[3,3,3,3,3,3,3,3,2],[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem norm30 : (rows30.map (sourceTerm 26 X)).sum = (777954207420149760000000 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 26 X true)).sum = (109633356520977010804992000000 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 26 X false)).sum = (92829545640701775988992000000 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem norm31 : (rows31.map (sourceTerm 26 X)).sum = (538714445179502592000000 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 26 X true)).sum = (14005956538313605128801510956535552000000 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 26 X false)).sum = (14005959414821189405701530341674752000000 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel


#print axioms trg31
end
end KiwiLean.S0047.FiniteAtlas26
