import KiwiLean.S0047.FiniteAtlas26Tree7
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows12 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem norm12 : (rows12.map (sourceTerm 26 X)).sum = (151289305402435200000 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 26 X true)).sum = (158881652720425500913167120000000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 26 X false)).sum = (172646626781800929762884880000000 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem norm13 : (rows13.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 26 X true)).sum = (4073825043899713317655440000000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 26 X false)).sum = (4073825043899713317655440000000 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by
  simp only [rows14,List.all_cons,List.all_nil,Bool.and_true]
  exact pass67108180
theorem norm14 : (rows14.map (sourceTerm 26 X)).sum = (1471750169420596665600000 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 26 X true)).sum = (8024167644534520285003839401760000000 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 26 X false)).sum = (8158074022470559887990573323040000000 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem norm15 : (rows15.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 26 X true)).sum = (2908711081344395308805984160000000 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 26 X false)).sum = (2908711081344395308805984160000000 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by
  simp only [rows16,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass67097940,by decide +kernel⟩
theorem norm16 : (rows16.map (sourceTerm 26 X)).sum = (59113785006199123200000 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 26 X true)).sum = (332275900151984055426526086720000000 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 26 X false)).sum = (337654335297254787233921378880000000 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,1,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by
  simp only [rows17,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass66934100,by decide +kernel⟩
theorem norm17 : (rows17.map (sourceTerm 26 X)).sum = (1139581358525610000000000 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 26 X true)).sum = (4405221371269097274592284588000000000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 26 X false)).sum = (4508905553037305081126052588000000000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,2,2,1,1,1],[3,2,2,2,2,2,2,2,2,2,2,2,1]]
theorem src18 : rows18.all sourceCheck = true := by
  simp only [rows18,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass64312660,by decide +kernel⟩
theorem norm18 : (rows18.map (sourceTerm 26 X)).sum = (957248341161512400000000 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 26 X true)).sum = (3926995242439095119484609818400000000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 26 X false)).sum = (4014089955124389676972974938400000000 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem norm19 : (rows19.map (sourceTerm 26 X)).sum = (877730120176461552000000 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 26 X true)).sum = (83656579166043393372711500515015152000000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 26 X false)).sum = (83656578082140085439568259304147952000000 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel

def rows20 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem norm20 : (rows20.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 26 X true)).sum = (166768722833527694880000000 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 26 X false)).sum = (166768722833527694880000000 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem norm21 : (rows21.map (sourceTerm 26 X)).sum = (1069825972944589660800000 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 26 X true)).sum = (8551117702041408847116672788880000000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 26 X false)).sum = (8549796580794305800189924698000000000 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel


#print axioms trg21
end
end KiwiLean.S0047.FiniteAtlas26
