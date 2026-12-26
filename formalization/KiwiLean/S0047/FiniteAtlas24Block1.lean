import KiwiLean.S0047.FiniteAtlas24Tree1
import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows3 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem norm3 : (rows3.map (sourceTerm 24 X)).sum = (547357970266354059120 : ℤ) := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 24 X true)).sum = (3957472765441924770032128484590320 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 24 X false)).sum = (3802520314448674960219722883396080 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem norm4 : (rows4.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 24 X true)).sum = (9283251547788365002954478244480 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 24 X false)).sum = (9283251547788365002954478244480 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.and_true]
  exact pass16775850
theorem norm5 : (rows5.map (sourceTerm 24 X)).sum = (723030560229905928000 : ℤ) := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 24 X true)).sum = (261735533043191276015548691369280 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 24 X false)).sum = (57051645100300686772858755113280 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem norm6 : (rows6.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 24 X true)).sum = (1327504971333736195422490388960640 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 24 X false)).sum = (1327504971333736195422490388960640 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by
  simp only [rows7,List.all_cons,List.all_nil,Bool.and_true]
  exact pass16755370
theorem norm7 : (rows7.map (sourceTerm 24 X)).sum = (3170501178839791196400 : ℤ) := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 24 X true)).sum = (7922729269740672842688789424268400 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 24 X false)).sum = (7025186975254398233597148890655600 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem norm8 : (rows8.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 24 X true)).sum = (23231336998340383419893581806811200 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 24 X false)).sum = (23231336998340383419893581806811200 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel


#print axioms trg8
end
end KiwiLean.S0047.FiniteAtlas24
