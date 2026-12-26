import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows65 : List (List ℕ) := [[7,7,6,5],[7,7,7,1,1,1,1],[7,7,7,2,1,1],[7,7,7,2,2],[7,7,7,3,1],[7,7,7,4],[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1,1,1,1],[8,2,2,2,2,2,2,1,1,1,1,1],[8,2,2,2,2,2,2,2,1,1,1],[8,2,2,2,2,2,2,2,2,1],[8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src65 : rows65.all sourceCheck = true := by decide +kernel
theorem norm65 : (rows65.map (sourceTerm 25 X)).sum = (271333120291504128000000 : ℤ) := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 25 X true)).sum = (27199637902999447142400000 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 25 X false)).sum = (33711632789995546214400000 : ℤ) := by decide +kernel
theorem trg65 : rows65.all targetCheck = true := by decide +kernel

def rows66 : List (List ℕ) := [[8,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1,1,1],[8,3,2,2,2,2,1,1,1,1,1,1],[8,3,2,2,2,2,2,1,1,1,1],[8,3,2,2,2,2,2,2,1,1],[8,3,2,2,2,2,2,2,2],[8,3,3,1,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1,1,1,1],[8,3,3,2,2,2,1,1,1,1,1],[8,3,3,2,2,2,2,1,1,1],[8,3,3,2,2,2,2,2,1],[8,3,3,3,1,1,1,1,1,1,1,1],[8,3,3,3,2,1,1,1,1,1,1],[8,3,3,3,2,2,1,1,1,1]]
theorem src66 : rows66.all sourceCheck = true := by decide +kernel
theorem norm66 : (rows66.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg66 : rows66.all targetCheck = true := by decide +kernel

def rows67 : List (List ℕ) := [[8,3,3,3,2,2,2,1,1],[8,3,3,3,2,2,2,2],[8,3,3,3,3,1,1,1,1,1],[8,3,3,3,3,2,1,1,1],[8,3,3,3,3,2,2,1],[8,3,3,3,3,3,1,1],[8,3,3,3,3,3,2],[8,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1,1,1,1],[8,4,2,2,2,2,1,1,1,1,1],[8,4,2,2,2,2,2,1,1,1],[8,4,2,2,2,2,2,2,1],[8,4,3,1,1,1,1,1,1,1,1,1,1],[8,4,3,2,1,1,1,1,1,1,1,1]]
theorem src67 : rows67.all sourceCheck = true := by decide +kernel
theorem norm67 : (rows67.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg67 : rows67.all targetCheck = true := by decide +kernel

def rows68 : List (List ℕ) := [[8,4,3,2,2,1,1,1,1,1,1],[8,4,3,2,2,2,1,1,1,1],[8,4,3,2,2,2,2,1,1],[8,4,3,2,2,2,2,2],[8,4,3,3,1,1,1,1,1,1,1],[8,4,3,3,2,1,1,1,1,1],[8,4,3,3,2,2,1,1,1],[8,4,3,3,2,2,2,1],[8,4,3,3,3,1,1,1,1],[8,4,3,3,3,2,1,1],[8,4,3,3,3,2,2],[8,4,3,3,3,3,1],[8,4,4,1,1,1,1,1,1,1,1,1],[8,4,4,2,1,1,1,1,1,1,1],[8,4,4,2,2,1,1,1,1,1],[8,4,4,2,2,2,1,1,1]]
theorem src68 : rows68.all sourceCheck = true := by decide +kernel
theorem norm68 : (rows68.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg68 : rows68.all targetCheck = true := by decide +kernel

def rows69 : List (List ℕ) := [[8,4,4,2,2,2,2,1],[8,4,4,3,1,1,1,1,1,1],[8,4,4,3,2,1,1,1,1],[8,4,4,3,2,2,1,1],[8,4,4,3,2,2,2],[8,4,4,3,3,1,1,1],[8,4,4,3,3,2,1],[8,4,4,3,3,3],[8,4,4,4,1,1,1,1,1],[8,4,4,4,2,1,1,1],[8,4,4,4,2,2,1],[8,4,4,4,3,1,1],[8,4,4,4,3,2],[8,4,4,4,4,1],[8,5,1,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1,1,1]]
theorem src69 : rows69.all sourceCheck = true := by decide +kernel
theorem norm69 : (rows69.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg69 : rows69.all targetCheck = true := by decide +kernel

def rows70 : List (List ℕ) := [[8,5,2,2,1,1,1,1,1,1,1,1],[8,5,2,2,2,1,1,1,1,1,1],[8,5,2,2,2,2,1,1,1,1],[8,5,2,2,2,2,2,1,1],[8,5,2,2,2,2,2,2],[8,5,3,1,1,1,1,1,1,1,1,1],[8,5,3,2,1,1,1,1,1,1,1],[8,5,3,2,2,1,1,1,1,1],[8,5,3,2,2,2,1,1,1],[8,5,3,2,2,2,2,1],[8,5,3,3,1,1,1,1,1,1],[8,5,3,3,2,1,1,1,1],[8,5,3,3,2,2,1,1],[8,5,3,3,2,2,2],[8,5,3,3,3,1,1,1],[8,5,3,3,3,2,1]]
theorem src70 : rows70.all sourceCheck = true := by decide +kernel
theorem norm70 : (rows70.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg70 : rows70.all targetCheck = true := by decide +kernel

def rows71 : List (List ℕ) := [[8,5,3,3,3,3],[8,5,4,1,1,1,1,1,1,1,1],[8,5,4,2,1,1,1,1,1,1],[8,5,4,2,2,1,1,1,1],[8,5,4,2,2,2,1,1],[8,5,4,2,2,2,2],[8,5,4,3,1,1,1,1,1],[8,5,4,3,2,1,1,1],[8,5,4,3,2,2,1],[8,5,4,3,3,1,1],[8,5,4,3,3,2],[8,5,4,4,1,1,1,1],[8,5,4,4,2,1,1],[8,5,4,4,2,2],[8,5,4,4,3,1],[8,5,4,4,4]]
theorem src71 : rows71.all sourceCheck = true := by decide +kernel
theorem norm71 : (rows71.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg71 : rows71.all targetCheck = true := by decide +kernel

def rows72 : List (List ℕ) := [[8,5,5,1,1,1,1,1,1,1],[8,5,5,2,1,1,1,1,1],[8,5,5,2,2,1,1,1],[8,5,5,2,2,2,1],[8,5,5,3,1,1,1,1],[8,5,5,3,2,1,1],[8,5,5,3,2,2],[8,5,5,3,3,1],[8,5,5,4,1,1,1],[8,5,5,4,2,1],[8,5,5,4,3],[8,5,5,5,1,1],[8,5,5,5,2],[8,6,1,1,1,1,1,1,1,1,1,1,1],[8,6,2,1,1,1,1,1,1,1,1,1],[8,6,2,2,1,1,1,1,1,1,1]]
theorem src72 : rows72.all sourceCheck = true := by decide +kernel
theorem norm72 : (rows72.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg72 : rows72.all targetCheck = true := by decide +kernel

def rows73 : List (List ℕ) := [[8,6,2,2,2,1,1,1,1,1],[8,6,2,2,2,2,1,1,1],[8,6,2,2,2,2,2,1],[8,6,3,1,1,1,1,1,1,1,1],[8,6,3,2,1,1,1,1,1,1],[8,6,3,2,2,1,1,1,1],[8,6,3,2,2,2,1,1],[8,6,3,2,2,2,2],[8,6,3,3,1,1,1,1,1],[8,6,3,3,2,1,1,1],[8,6,3,3,2,2,1],[8,6,3,3,3,1,1],[8,6,3,3,3,2],[8,6,4,1,1,1,1,1,1,1],[8,6,4,2,1,1,1,1,1],[8,6,4,2,2,1,1,1]]
theorem src73 : rows73.all sourceCheck = true := by decide +kernel
theorem norm73 : (rows73.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg73 : rows73.all targetCheck = true := by decide +kernel

def rows74 : List (List ℕ) := [[8,6,4,2,2,2,1],[8,6,4,3,1,1,1,1],[8,6,4,3,2,1,1],[8,6,4,3,2,2],[8,6,4,3,3,1],[8,6,4,4,1,1,1],[8,6,4,4,2,1],[8,6,4,4,3],[8,6,5,1,1,1,1,1,1],[8,6,5,2,1,1,1,1],[8,6,5,2,2,1,1],[8,6,5,2,2,2],[8,6,5,3,1,1,1],[8,6,5,3,2,1],[8,6,5,3,3],[8,6,5,4,1,1]]
theorem src74 : rows74.all sourceCheck = true := by decide +kernel
theorem norm74 : (rows74.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg74 : rows74.all targetCheck = true := by decide +kernel

def rows75 : List (List ℕ) := [[8,6,5,4,2],[8,6,5,5,1],[8,6,6,1,1,1,1,1],[8,6,6,2,1,1,1],[8,6,6,2,2,1],[8,6,6,3,1,1],[8,6,6,3,2],[8,6,6,4,1],[8,6,6,5],[8,7,1,1,1,1,1,1,1,1,1,1],[8,7,2,1,1,1,1,1,1,1,1],[8,7,2,2,1,1,1,1,1,1],[8,7,2,2,2,1,1,1,1],[8,7,2,2,2,2,1,1],[8,7,2,2,2,2,2],[8,7,3,1,1,1,1,1,1,1]]
theorem src75 : rows75.all sourceCheck = true := by decide +kernel
theorem norm75 : (rows75.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg75 : rows75.all targetCheck = true := by decide +kernel

def rows76 : List (List ℕ) := [[8,7,3,2,1,1,1,1,1],[8,7,3,2,2,1,1,1],[8,7,3,2,2,2,1],[8,7,3,3,1,1,1,1],[8,7,3,3,2,1,1],[8,7,3,3,2,2],[8,7,3,3,3,1],[8,7,4,1,1,1,1,1,1],[8,7,4,2,1,1,1,1],[8,7,4,2,2,1,1],[8,7,4,2,2,2],[8,7,4,3,1,1,1],[8,7,4,3,2,1],[8,7,4,3,3],[8,7,4,4,1,1],[8,7,4,4,2]]
theorem src76 : rows76.all sourceCheck = true := by decide +kernel
theorem norm76 : (rows76.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg76 : rows76.all targetCheck = true := by decide +kernel

def rows77 : List (List ℕ) := [[8,7,5,1,1,1,1,1],[8,7,5,2,1,1,1],[8,7,5,2,2,1],[8,7,5,3,1,1],[8,7,5,3,2],[8,7,5,4,1],[8,7,5,5],[8,7,6,1,1,1,1],[8,7,6,2,1,1],[8,7,6,2,2],[8,7,6,3,1],[8,7,6,4],[8,7,7,1,1,1],[8,7,7,2,1],[8,7,7,3],[8,8,1,1,1,1,1,1,1,1,1]]
theorem src77 : rows77.all sourceCheck = true := by decide +kernel
theorem norm77 : (rows77.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg77 : rows77.all targetCheck = true := by decide +kernel

def rows78 : List (List ℕ) := [[8,8,2,1,1,1,1,1,1,1],[8,8,2,2,1,1,1,1,1],[8,8,2,2,2,1,1,1],[8,8,2,2,2,2,1],[8,8,3,1,1,1,1,1,1],[8,8,3,2,1,1,1,1],[8,8,3,2,2,1,1],[8,8,3,2,2,2],[8,8,3,3,1,1,1],[8,8,3,3,2,1],[8,8,3,3,3],[8,8,4,1,1,1,1,1],[8,8,4,2,1,1,1],[8,8,4,2,2,1],[8,8,4,3,1,1],[8,8,4,3,2]]
theorem src78 : rows78.all sourceCheck = true := by decide +kernel
theorem norm78 : (rows78.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg78 : rows78.all targetCheck = true := by decide +kernel

def rows79 : List (List ℕ) := [[8,8,4,4,1],[8,8,5,1,1,1,1],[8,8,5,2,1,1],[8,8,5,2,2],[8,8,5,3,1],[8,8,5,4],[8,8,6,1,1,1],[8,8,6,2,1],[8,8,6,3],[8,8,7,1,1],[8,8,7,2],[8,8,8,1],[9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src79 : rows79.all sourceCheck = true := by decide +kernel
theorem norm79 : (rows79.map (sourceTerm 25 X)).sum = (251611181467387822080000 : ℤ) := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 25 X true)).sum = (6737693060574507434784608747520000 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 25 X false)).sum = (6738228972262138453454613381120000 : ℤ) := by decide +kernel
theorem trg79 : rows79.all targetCheck = true := by decide +kernel

def rows80 : List (List ℕ) := [[9,2,2,2,2,1,1,1,1,1,1,1,1],[9,2,2,2,2,2,1,1,1,1,1,1],[9,2,2,2,2,2,2,1,1,1,1],[9,2,2,2,2,2,2,2,1,1],[9,2,2,2,2,2,2,2,2],[9,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1,1,1,1],[9,3,2,2,2,1,1,1,1,1,1,1],[9,3,2,2,2,2,1,1,1,1,1],[9,3,2,2,2,2,2,1,1,1],[9,3,2,2,2,2,2,2,1],[9,3,3,1,1,1,1,1,1,1,1,1,1],[9,3,3,2,1,1,1,1,1,1,1,1],[9,3,3,2,2,1,1,1,1,1,1],[9,3,3,2,2,2,1,1,1,1]]
theorem src80 : rows80.all sourceCheck = true := by decide +kernel
theorem norm80 : (rows80.map (sourceTerm 25 X)).sum = (337117212655988244480000 : ℤ) := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 25 X true)).sum = (28279406222349316894564024320000 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 25 X false)).sum = (28285560969964570087249674240000 : ℤ) := by decide +kernel
theorem trg80 : rows80.all targetCheck = true := by decide +kernel

def rows81 : List (List ℕ) := [[9,3,3,2,2,2,2,1,1],[9,3,3,2,2,2,2,2],[9,3,3,3,1,1,1,1,1,1,1],[9,3,3,3,2,1,1,1,1,1],[9,3,3,3,2,2,1,1,1],[9,3,3,3,2,2,2,1],[9,3,3,3,3,1,1,1,1],[9,3,3,3,3,2,1,1],[9,3,3,3,3,2,2],[9,3,3,3,3,3,1],[9,4,1,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1,1,1,1],[9,4,2,2,1,1,1,1,1,1,1,1],[9,4,2,2,2,1,1,1,1,1,1],[9,4,2,2,2,2,1,1,1,1],[9,4,2,2,2,2,2,1,1]]
theorem src81 : rows81.all sourceCheck = true := by decide +kernel
theorem norm81 : (rows81.map (sourceTerm 25 X)).sum = (263434228967669760000000 : ℤ) := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 25 X true)).sum = (59559859741730649900318720000 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 25 X false)).sum = (59558433144059932673310720000 : ℤ) := by decide +kernel
theorem trg81 : rows81.all targetCheck = true := by decide +kernel

def rows82 : List (List ℕ) := [[9,4,2,2,2,2,2,2],[9,4,3,1,1,1,1,1,1,1,1,1],[9,4,3,2,1,1,1,1,1,1,1],[9,4,3,2,2,1,1,1,1,1],[9,4,3,2,2,2,1,1,1],[9,4,3,2,2,2,2,1],[9,4,3,3,1,1,1,1,1,1],[9,4,3,3,2,1,1,1,1],[9,4,3,3,2,2,1,1],[9,4,3,3,2,2,2],[9,4,3,3,3,1,1,1],[9,4,3,3,3,2,1],[9,4,3,3,3,3],[9,4,4,1,1,1,1,1,1,1,1],[9,4,4,2,1,1,1,1,1,1],[9,4,4,2,2,1,1,1,1]]
theorem src82 : rows82.all sourceCheck = true := by decide +kernel
theorem norm82 : (rows82.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 25 X true)).sum = (4855130125949638331596800000 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 25 X false)).sum = (4855130125949638331596800000 : ℤ) := by decide +kernel
theorem trg82 : rows82.all targetCheck = true := by decide +kernel

def rows83 : List (List ℕ) := [[9,4,4,2,2,2,1,1],[9,4,4,2,2,2,2],[9,4,4,3,1,1,1,1,1],[9,4,4,3,2,1,1,1],[9,4,4,3,2,2,1],[9,4,4,3,3,1,1],[9,4,4,3,3,2],[9,4,4,4,1,1,1,1],[9,4,4,4,2,1,1],[9,4,4,4,2,2],[9,4,4,4,3,1],[9,4,4,4,4],[9,5,1,1,1,1,1,1,1,1,1,1,1],[9,5,2,1,1,1,1,1,1,1,1,1],[9,5,2,2,1,1,1,1,1,1,1],[9,5,2,2,2,1,1,1,1,1]]
theorem src83 : rows83.all sourceCheck = true := by decide +kernel
theorem norm83 : (rows83.map (sourceTerm 25 X)).sum = (80378757191030538240000 : ℤ) := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 25 X true)).sum = (595126597497445502272143360000 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 25 X false)).sum = (594200634214604830471618560000 : ℤ) := by decide +kernel
theorem trg83 : rows83.all targetCheck = true := by decide +kernel

def rows84 : List (List ℕ) := [[9,5,2,2,2,2,1,1,1],[9,5,2,2,2,2,2,1],[9,5,3,1,1,1,1,1,1,1,1],[9,5,3,2,1,1,1,1,1,1],[9,5,3,2,2,1,1,1,1],[9,5,3,2,2,2,1,1],[9,5,3,2,2,2,2],[9,5,3,3,1,1,1,1,1],[9,5,3,3,2,1,1,1],[9,5,3,3,2,2,1],[9,5,3,3,3,1,1],[9,5,3,3,3,2],[9,5,4,1,1,1,1,1,1,1],[9,5,4,2,1,1,1,1,1],[9,5,4,2,2,1,1,1],[9,5,4,2,2,2,1]]
theorem src84 : rows84.all sourceCheck = true := by decide +kernel
theorem norm84 : (rows84.map (sourceTerm 25 X)).sum = (424574920410047447040000 : ℤ) := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 25 X true)).sum = (2333262417766003633029120000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 25 X false)).sum = (2378643786578492003450880000 : ℤ) := by decide +kernel
theorem trg84 : rows84.all targetCheck = true := by decide +kernel

def rows85 : List (List ℕ) := [[9,5,4,3,1,1,1,1],[9,5,4,3,2,1,1],[9,5,4,3,2,2],[9,5,4,3,3,1],[9,5,4,4,1,1,1],[9,5,4,4,2,1],[9,5,4,4,3],[9,5,5,1,1,1,1,1,1],[9,5,5,2,1,1,1,1],[9,5,5,2,2,1,1],[9,5,5,2,2,2],[9,5,5,3,1,1,1],[9,5,5,3,2,1],[9,5,5,3,3],[9,5,5,4,1,1],[9,5,5,4,2]]
theorem src85 : rows85.all sourceCheck = true := by decide +kernel
theorem norm85 : (rows85.map (sourceTerm 25 X)).sum = (275754845214773084160000 : ℤ) := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 25 X true)).sum = (159907170797322302914560000 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 25 X false)).sum = (124610550609831348142080000 : ℤ) := by decide +kernel
theorem trg85 : rows85.all targetCheck = true := by decide +kernel

def rows86 : List (List ℕ) := [[9,5,5,5,1],[9,6,1,1,1,1,1,1,1,1,1,1],[9,6,2,1,1,1,1,1,1,1,1],[9,6,2,2,1,1,1,1,1,1],[9,6,2,2,2,1,1,1,1],[9,6,2,2,2,2,1,1],[9,6,2,2,2,2,2],[9,6,3,1,1,1,1,1,1,1],[9,6,3,2,1,1,1,1,1],[9,6,3,2,2,1,1,1],[9,6,3,2,2,2,1],[9,6,3,3,1,1,1,1],[9,6,3,3,2,1,1],[9,6,3,3,2,2],[9,6,3,3,3,1],[9,6,4,1,1,1,1,1,1]]
theorem src86 : rows86.all sourceCheck = true := by decide +kernel
theorem norm86 : (rows86.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 25 X true)).sum = (67593494545555594936320000 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 25 X false)).sum = (67593494545555594936320000 : ℤ) := by decide +kernel
theorem trg86 : rows86.all targetCheck = true := by decide +kernel

def rows87 : List (List ℕ) := [[9,6,4,2,1,1,1,1],[9,6,4,2,2,1,1],[9,6,4,2,2,2],[9,6,4,3,1,1,1],[9,6,4,3,2,1],[9,6,4,3,3],[9,6,4,4,1,1],[9,6,4,4,2],[9,6,5,1,1,1,1,1],[9,6,5,2,1,1,1],[9,6,5,2,2,1],[9,6,5,3,1,1],[9,6,5,3,2],[9,6,5,4,1],[9,6,5,5],[9,6,6,1,1,1,1]]
theorem src87 : rows87.all sourceCheck = true := by decide +kernel
theorem norm87 : (rows87.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 25 X true)).sum = (136866321508265707438080000 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 25 X false)).sum = (136866321508265707438080000 : ℤ) := by decide +kernel
theorem trg87 : rows87.all targetCheck = true := by decide +kernel

def rows88 : List (List ℕ) := [[9,6,6,2,1,1],[9,6,6,2,2],[9,6,6,3,1],[9,6,6,4],[9,7,1,1,1,1,1,1,1,1,1],[9,7,2,1,1,1,1,1,1,1],[9,7,2,2,1,1,1,1,1],[9,7,2,2,2,1,1,1],[9,7,2,2,2,2,1],[9,7,3,1,1,1,1,1,1],[9,7,3,2,1,1,1,1],[9,7,3,2,2,1,1],[9,7,3,2,2,2],[9,7,3,3,1,1,1],[9,7,3,3,2,1],[9,7,3,3,3]]
theorem src88 : rows88.all sourceCheck = true := by decide +kernel
theorem norm88 : (rows88.map (sourceTerm 25 X)).sum = (397061965331929497600000 : ℤ) := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 25 X true)).sum = (20893512647685482348544000000 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 25 X false)).sum = (20608615997851570982092800000 : ℤ) := by decide +kernel
theorem trg88 : rows88.all targetCheck = true := by decide +kernel

def rows89 : List (List ℕ) := [[9,7,4,1,1,1,1,1],[9,7,4,2,1,1,1],[9,7,4,2,2,1],[9,7,4,3,1,1],[9,7,4,3,2],[9,7,4,4,1],[9,7,5,1,1,1,1],[9,7,5,2,1,1],[9,7,5,2,2],[9,7,5,3,1],[9,7,5,4],[9,7,6,1,1,1],[9,7,6,2,1],[9,7,6,3],[9,7,7,1,1],[9,7,7,2]]
theorem src89 : rows89.all sourceCheck = true := by decide +kernel
theorem norm89 : (rows89.map (sourceTerm 25 X)).sum = (337658994140538470400000 : ℤ) := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 25 X true)).sum = (7808364239499952128000000 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 25 X false)).sum = (11635166173092721459200000 : ℤ) := by decide +kernel
theorem trg89 : rows89.all targetCheck = true := by decide +kernel


#print axioms trg89
end
end KiwiLean.S0047.FiniteAtlas25
