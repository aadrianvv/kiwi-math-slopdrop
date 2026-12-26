import KiwiLean.S0047.FiniteAtlas25Tree5
import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows9 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem norm9 : (rows9.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 25 X true)).sum = (41063791035640468553110388736000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 25 X false)).sum = (41063791035640468553110388736000 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,2,1,1],[3,2,2,2,2,2,2,2,2,2,2,2]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem norm10 : (rows10.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 25 X true)).sum = (3408300893811878416031290490880000 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 25 X false)).sum = (3408300893811878416031290490880000 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem norm11 : (rows11.map (sourceTerm 25 X)).sum = (134112782067555106816000 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 25 X true)).sum = (2538994643204126176414452991735627776000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 25 X false)).sum = (2538994717015956144709342843239399424000 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by
  simp only [rows12,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass33554084,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm12 : (rows12.map (sourceTerm 25 X)).sum = (113040882098736463872000 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 25 X true)).sum = (155179004920448475595706757808128000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 25 X false)).sum = (155241219380847448610450014470144000 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,3,2,2,2,2,2,2,2,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,1,1,1],[3,3,2,2,2,2,2,2,2,2,2,1],[3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,2,1,1,1,1],[3,3,3,2,2,2,2,2,2,2,1,1],[3,3,3,2,2,2,2,2,2,2,2]]
theorem src13 : rows13.all sourceCheck = true := by
  simp only [rows13,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass33551652,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm13 : (rows13.map (sourceTerm 25 X)).sum = (79975805262481063936000 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 25 X true)).sum = (617818623104392755131017599123456000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 25 X false)).sum = (617819713293622480978490869940224000 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,1,1,1,1,1],[3,3,3,3,2,2,2,2,2,1,1,1],[3,3,3,3,2,2,2,2,2,2,1],[3,3,3,3,3,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,1,1,1,1,1,1],[3,3,3,3,3,2,2,2,1,1,1,1],[3,3,3,3,3,2,2,2,2,1,1],[3,3,3,3,3,2,2,2,2,2],[3,3,3,3,3,3,1,1,1,1,1,1,1],[3,3,3,3,3,3,2,1,1,1,1,1],[3,3,3,3,3,3,2,2,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by
  simp only [rows14,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass33532196,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass33540388,by decide +kernel,pass33376548,by decide +kernel,by decide +kernel,by decide +kernel,pass33442084,by decide +kernel,pass32131364⟩
theorem norm14 : (rows14.map (sourceTerm 25 X)).sum = (674071984438543122432000 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 25 X true)).sum = (1669407454537286526837612085248000 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 25 X false)).sum = (1669405072701175878439384645632000 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,3,3,3,3,3,2,2,2,1],[3,3,3,3,3,3,3,1,1,1,1],[3,3,3,3,3,3,3,2,1,1],[3,3,3,3,3,3,3,2,2],[3,3,3,3,3,3,3,3,1],[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,1,1,1],[4,2,2,2,2,2,2,2,2,2,2,1]]
theorem src15 : rows15.all sourceCheck = true := by
  simp only [rows15,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass32655652,by decide +kernel,pass22169892,pass26364196,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm15 : (rows15.map (sourceTerm 25 X)).sum = (341278668365181747200000 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 25 X true)).sum = (44125268523888100865543432149401600 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 25 X false)).sum = (44125269673220510079926541064601600 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,1,1,1,1],[4,3,2,2,2,2,2,2,2,2,1,1],[4,3,2,2,2,2,2,2,2,2,2]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem norm16 : (rows16.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 25 X true)).sum = (675802264578048050068514144256000 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 25 X false)).sum = (675802264578048050068514144256000 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1,1,1],[4,3,3,2,2,2,2,2,2,1,1,1],[4,3,3,2,2,2,2,2,2,2,1],[4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1,1,1,1],[4,3,3,3,2,2,2,2,1,1,1,1],[4,3,3,3,2,2,2,2,2,1,1],[4,3,3,3,2,2,2,2,2,2],[4,3,3,3,3,1,1,1,1,1,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem norm17 : (rows17.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 25 X true)).sum = (2347361640952502301411508224000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 25 X false)).sum = (2347361640952502301411508224000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[4,3,3,3,3,2,1,1,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1,1,1],[4,3,3,3,3,2,2,2,1,1,1],[4,3,3,3,3,2,2,2,2,1],[4,3,3,3,3,3,1,1,1,1,1,1],[4,3,3,3,3,3,2,1,1,1,1],[4,3,3,3,3,3,2,2,1,1],[4,3,3,3,3,3,2,2,2],[4,3,3,3,3,3,3,1,1,1],[4,3,3,3,3,3,3,2,1],[4,3,3,3,3,3,3,3],[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem norm18 : (rows18.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 25 X true)).sum = (85841191812164537548800000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 25 X false)).sum = (85841191812164537548800000 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[4,4,2,2,2,2,2,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,2,1,1,1,1,1],[4,4,2,2,2,2,2,2,2,1,1,1],[4,4,2,2,2,2,2,2,2,2,1],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1,1,1,1],[4,4,3,2,2,2,2,2,1,1,1,1],[4,4,3,2,2,2,2,2,2,1,1],[4,4,3,2,2,2,2,2,2,2],[4,4,3,3,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem norm19 : (rows19.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel


#print axioms trg19
end
end KiwiLean.S0047.FiniteAtlas25
