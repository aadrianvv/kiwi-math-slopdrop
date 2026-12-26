import KiwiLean.S0047.FiniteAtlas27Tree10
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows24 : List (List ℕ) := [[3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem norm24 : (rows24.map (sourceTerm 27 X)).sum = (18162849250788802560000 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 27 X true)).sum = (3414482262783079309824178176000 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 27 X false)).sum = (4270714430347001002245175296000 : ℤ) := by decide +kernel

def rows25 : List (List ℕ) := [[3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,2,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,2,2,1,1,1,1],[3,3,3,2,2,2,2,2,2,2,2,1,1],[3,3,3,2,2,2,2,2,2,2,2,2]]
theorem src25 : rows25.all sourceCheck = true := by
  simp only [rows25,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134173988,by decide +kernel,pass133518628,by decide +kernel,pass123032868,by decide +kernel⟩
theorem norm25 : (rows25.map (sourceTerm 27 X)).sum = (2003028334195418449920000 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 27 X true)).sum = (1407806093897741485040433500160000 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 27 X false)).sum = (1502232759483021860226476544000000 : ℤ) := by decide +kernel

def rows26 : List (List ℕ) := [[3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,2,1,1,1,1,1]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem norm26 : (rows26.map (sourceTerm 27 X)).sum = (3385302838551882952704000 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 27 X true)).sum = (532307629422019033794361404334080000 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 27 X false)).sum = (532315669326683635557468630982656000 : ℤ) := by decide +kernel

def rows27 : List (List ℕ) := [[3,3,3,3,2,2,2,2,2,2,1,1,1],[3,3,3,3,2,2,2,2,2,2,2,1],[3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,2,1,1,1,1,1,1],[3,3,3,3,3,2,2,2,2,1,1,1,1],[3,3,3,3,3,2,2,2,2,2,1,1],[3,3,3,3,3,2,2,2,2,2,2],[3,3,3,3,3,3,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,3,2,1,1,1,1,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem norm27 : (rows27.map (sourceTerm 27 X)).sum = (2262879446033145139200000 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 27 X true)).sum = (2651236136633032692067176652800000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 27 X false)).sum = (2651681345798066551246409932800000 : ℤ) := by decide +kernel

def rows28 : List (List ℕ) := [[3,3,3,3,3,3,2,2,1,1,1,1,1],[3,3,3,3,3,3,2,2,2,1,1,1],[3,3,3,3,3,3,2,2,2,2,1],[3,3,3,3,3,3,3,1,1,1,1,1,1],[3,3,3,3,3,3,3,2,1,1,1,1],[3,3,3,3,3,3,3,2,2,1,1],[3,3,3,3,3,3,3,2,2,2],[3,3,3,3,3,3,3,3,1,1,1],[3,3,3,3,3,3,3,3,2,1],[3,3,3,3,3,3,3,3,3],[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem norm28 : (rows28.map (sourceTerm 27 X)).sum = (1029588778215309312000000 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 27 X true)).sum = (14676992602658013780472320000 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 27 X false)).sum = (10635318803278782405112320000 : ℤ) := by decide +kernel

def rows29 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem norm29 : (rows29.map (sourceTerm 27 X)).sum = (125765244102852540426240000 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 27 X true)).sum = (593707283205138181115628332772137361615360000 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 27 X false)).sum = (593707302957497975337416027830694417410560000 : ℤ) := by decide +kernel

def rows30 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem norm30 : (rows30.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 27 X true)).sum = (4312557594524725853648140800000 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 27 X false)).sum = (4312557594524725853648140800000 : ℤ) := by decide +kernel

def rows31 : List (List ℕ) := [[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src31 : rows31.all sourceCheck = true := by
  simp only [rows31,List.all_cons,List.all_nil,Bool.and_true]
  exact pass134217384
theorem norm31 : (rows31.map (sourceTerm 27 X)).sum = (3025930685181414506496000 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 27 X true)).sum = (57188139114521447405517427950610944000 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 27 X false)).sum = (57663383861450091921488761654209024000 : ℤ) := by decide +kernel

def rows32 : List (List ℕ) := [[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src32 : rows32.all sourceCheck = true := by
  simp only [rows32,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134212264,by decide +kernel⟩
theorem norm32 : (rows32.map (sourceTerm 27 X)).sum = (53637164193735682560000000 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 27 X true)).sum = (23524355628614872663903865962368000000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 27 X false)).sum = (31948468133258650192282286391168000000 : ℤ) := by decide +kernel

#print axioms neg32
end
end KiwiLean.S0047.FiniteAtlas27
