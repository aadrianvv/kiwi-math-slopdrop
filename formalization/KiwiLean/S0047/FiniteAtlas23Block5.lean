import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows65 : List (List ℕ) := [[6,6,4,4,1,1,1],[6,6,4,4,2,1],[6,6,4,4,3],[6,6,5,1,1,1,1,1,1],[6,6,5,2,1,1,1,1],[6,6,5,2,2,1,1],[6,6,5,2,2,2],[6,6,5,3,1,1,1],[6,6,5,3,2,1],[6,6,5,3,3],[6,6,5,4,1,1],[6,6,5,4,2],[6,6,5,5,1],[6,6,6,1,1,1,1,1],[6,6,6,2,1,1,1],[6,6,6,2,2,1]]
theorem src65 : rows65.all sourceCheck = true := by decide +kernel
theorem norm65 : (rows65.map (sourceTerm 23 X)).sum = (639119302711323033600 : ℤ) := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 23 X true)).sum = (428073491617131206246400 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 23 X false)).sum = (438758991869203663257600 : ℤ) := by decide +kernel
theorem trg65 : rows65.all targetCheck = true := by decide +kernel

def rows66 : List (List ℕ) := [[6,6,6,3,1,1],[6,6,6,3,2],[6,6,6,4,1],[6,6,6,5]]
theorem src66 : rows66.all sourceCheck = true := by decide +kernel
theorem norm66 : (rows66.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg66 : rows66.all targetCheck = true := by decide +kernel

def rows67 : List (List ℕ) := [[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src67 : rows67.all sourceCheck = true := by decide +kernel
theorem norm67 : (rows67.map (sourceTerm 23 X)).sum = (28845419002785000000 : ℤ) := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 23 X true)).sum = (4713839163943388471392785000000 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 23 X false)).sum = (4713885806985915974737785000000 : ℤ) := by decide +kernel
theorem trg67 : rows67.all targetCheck = true := by decide +kernel

def rows68 : List (List ℕ) := [[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,1,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1,1],[7,2,2,2,2,2,2,2,1,1],[7,2,2,2,2,2,2,2,2]]
theorem src68 : rows68.all sourceCheck = true := by decide +kernel
theorem norm68 : (rows68.map (sourceTerm 23 X)).sum = (195941205015355800000 : ℤ) := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 23 X true)).sum = (18339527527769110283775000000 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 23 X false)).sum = (18656364456278940612375000000 : ℤ) := by decide +kernel
theorem trg68 : rows68.all targetCheck = true := by decide +kernel

def rows69 : List (List ℕ) := [[7,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1,1],[7,3,2,2,2,2,2,1,1,1],[7,3,2,2,2,2,2,2,1],[7,3,3,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1,1],[7,3,3,2,2,2,1,1,1,1],[7,3,3,2,2,2,2,1,1],[7,3,3,2,2,2,2,2],[7,3,3,3,1,1,1,1,1,1,1],[7,3,3,3,2,1,1,1,1,1],[7,3,3,3,2,2,1,1,1]]
theorem src69 : rows69.all sourceCheck = true := by decide +kernel
theorem norm69 : (rows69.map (sourceTerm 23 X)).sum = (539350895282411520000 : ℤ) := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 23 X true)).sum = (56433356806094286150021120000 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 23 X false)).sum = (56452317621604815430840320000 : ℤ) := by decide +kernel
theorem trg69 : rows69.all targetCheck = true := by decide +kernel

def rows70 : List (List ℕ) := [[7,3,3,3,2,2,2,1],[7,3,3,3,3,1,1,1,1],[7,3,3,3,3,2,1,1],[7,3,3,3,3,2,2],[7,3,3,3,3,3,1],[7,4,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1,1,1,1],[7,4,2,2,2,1,1,1,1,1,1],[7,4,2,2,2,2,1,1,1,1],[7,4,2,2,2,2,2,1,1],[7,4,2,2,2,2,2,2],[7,4,3,1,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1,1],[7,4,3,2,2,1,1,1,1,1],[7,4,3,2,2,2,1,1,1]]
theorem src70 : rows70.all sourceCheck = true := by decide +kernel
theorem norm70 : (rows70.map (sourceTerm 23 X)).sum = (447038704355443200000 : ℤ) := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 23 X true)).sum = (196234986740849473697280000 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 23 X false)).sum = (186213132721390410155520000 : ℤ) := by decide +kernel
theorem trg70 : rows70.all targetCheck = true := by decide +kernel

def rows71 : List (List ℕ) := [[7,4,3,2,2,2,2,1],[7,4,3,3,1,1,1,1,1,1],[7,4,3,3,2,1,1,1,1],[7,4,3,3,2,2,1,1],[7,4,3,3,2,2,2],[7,4,3,3,3,1,1,1],[7,4,3,3,3,2,1],[7,4,3,3,3,3],[7,4,4,1,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1,1],[7,4,4,2,2,1,1,1,1],[7,4,4,2,2,2,1,1],[7,4,4,2,2,2,2],[7,4,4,3,1,1,1,1,1],[7,4,4,3,2,1,1,1],[7,4,4,3,2,2,1]]
theorem src71 : rows71.all sourceCheck = true := by decide +kernel
theorem norm71 : (rows71.map (sourceTerm 23 X)).sum = (396991741835969280000 : ℤ) := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 23 X true)).sum = (768199324202519489280000 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 23 X false)).sum = (840228479967557640960000 : ℤ) := by decide +kernel
theorem trg71 : rows71.all targetCheck = true := by decide +kernel

def rows72 : List (List ℕ) := [[7,4,4,3,3,1,1],[7,4,4,3,3,2],[7,4,4,4,1,1,1,1],[7,4,4,4,2,1,1],[7,4,4,4,2,2],[7,4,4,4,3,1],[7,4,4,4,4],[7,5,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1,1],[7,5,2,2,2,2,1,1,1],[7,5,2,2,2,2,2,1],[7,5,3,1,1,1,1,1,1,1,1],[7,5,3,2,1,1,1,1,1,1],[7,5,3,2,2,1,1,1,1]]
theorem src72 : rows72.all sourceCheck = true := by decide +kernel
theorem norm72 : (rows72.map (sourceTerm 23 X)).sum = (121021035701005440000 : ℤ) := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 23 X true)).sum = (12950853747632760960000 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 23 X false)).sum = (24716342516445740160000 : ℤ) := by decide +kernel
theorem trg72 : rows72.all targetCheck = true := by decide +kernel

def rows73 : List (List ℕ) := [[7,5,3,2,2,2,1,1],[7,5,3,2,2,2,2],[7,5,3,3,1,1,1,1,1],[7,5,3,3,2,1,1,1],[7,5,3,3,2,2,1],[7,5,3,3,3,1,1],[7,5,3,3,3,2],[7,5,4,1,1,1,1,1,1,1],[7,5,4,2,1,1,1,1,1],[7,5,4,2,2,1,1,1],[7,5,4,2,2,2,1],[7,5,4,3,1,1,1,1],[7,5,4,3,2,1,1],[7,5,4,3,2,2],[7,5,4,3,3,1],[7,5,4,4,1,1,1]]
theorem src73 : rows73.all sourceCheck = true := by decide +kernel
theorem norm73 : (rows73.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg73 : rows73.all targetCheck = true := by decide +kernel

def rows74 : List (List ℕ) := [[7,5,4,4,2,1],[7,5,4,4,3],[7,5,5,1,1,1,1,1,1],[7,5,5,2,1,1,1,1],[7,5,5,2,2,1,1],[7,5,5,2,2,2],[7,5,5,3,1,1,1],[7,5,5,3,2,1],[7,5,5,3,3],[7,5,5,4,1,1],[7,5,5,4,2],[7,5,5,5,1],[7,6,1,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1,1],[7,6,2,2,1,1,1,1,1,1],[7,6,2,2,2,1,1,1,1]]
theorem src74 : rows74.all sourceCheck = true := by decide +kernel
theorem norm74 : (rows74.map (sourceTerm 23 X)).sum = (142126249432527360000 : ℤ) := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 23 X true)).sum = (620822418179114511360000 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 23 X false)).sum = (1217752665795729423360000 : ℤ) := by decide +kernel
theorem trg74 : rows74.all targetCheck = true := by decide +kernel

def rows75 : List (List ℕ) := [[7,6,2,2,2,2,1,1],[7,6,2,2,2,2,2],[7,6,3,1,1,1,1,1,1,1],[7,6,3,2,1,1,1,1,1],[7,6,3,2,2,1,1,1],[7,6,3,2,2,2,1],[7,6,3,3,1,1,1,1],[7,6,3,3,2,1,1],[7,6,3,3,2,2],[7,6,3,3,3,1],[7,6,4,1,1,1,1,1,1],[7,6,4,2,1,1,1,1],[7,6,4,2,2,1,1],[7,6,4,2,2,2],[7,6,4,3,1,1,1],[7,6,4,3,2,1]]
theorem src75 : rows75.all sourceCheck = true := by decide +kernel
theorem norm75 : (rows75.map (sourceTerm 23 X)).sum = (349438222288995840000 : ℤ) := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 23 X true)).sum = (1528887329553450746880000 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 23 X false)).sum = (1497110892311904629760000 : ℤ) := by decide +kernel
theorem trg75 : rows75.all targetCheck = true := by decide +kernel

def rows76 : List (List ℕ) := [[7,6,4,3,3],[7,6,4,4,1,1],[7,6,4,4,2],[7,6,5,1,1,1,1,1],[7,6,5,2,1,1,1],[7,6,5,2,2,1],[7,6,5,3,1,1],[7,6,5,3,2],[7,6,5,4,1],[7,6,5,5],[7,6,6,1,1,1,1],[7,6,6,2,1,1],[7,6,6,2,2],[7,6,6,3,1],[7,6,6,4],[7,7,1,1,1,1,1,1,1,1,1]]
theorem src76 : rows76.all sourceCheck = true := by decide +kernel
theorem norm76 : (rows76.map (sourceTerm 23 X)).sum = (380428156375787520000 : ℤ) := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 23 X true)).sum = (38171049847593062400000 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 23 X false)).sum = (18371687821383536640000 : ℤ) := by decide +kernel
theorem trg76 : rows76.all targetCheck = true := by decide +kernel

def rows77 : List (List ℕ) := [[7,7,2,1,1,1,1,1,1,1],[7,7,2,2,1,1,1,1,1],[7,7,2,2,2,1,1,1],[7,7,2,2,2,2,1],[7,7,3,1,1,1,1,1,1],[7,7,3,2,1,1,1,1],[7,7,3,2,2,1,1],[7,7,3,2,2,2],[7,7,3,3,1,1,1],[7,7,3,3,2,1],[7,7,3,3,3],[7,7,4,1,1,1,1,1],[7,7,4,2,1,1,1],[7,7,4,2,2,1],[7,7,4,3,1,1],[7,7,4,3,2]]
theorem src77 : rows77.all sourceCheck = true := by decide +kernel
theorem norm77 : (rows77.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg77 : rows77.all targetCheck = true := by decide +kernel

def rows78 : List (List ℕ) := [[7,7,4,4,1],[7,7,5,1,1,1,1],[7,7,5,2,1,1],[7,7,5,2,2],[7,7,5,3,1],[7,7,5,4],[7,7,6,1,1,1],[7,7,6,2,1],[7,7,6,3],[7,7,7,1,1],[7,7,7,2],[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1]]
theorem src78 : rows78.all sourceCheck = true := by decide +kernel
theorem norm78 : (rows78.map (sourceTerm 23 X)).sum = (501652229575982284800 : ℤ) := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 23 X true)).sum = (746348475396987813969847388160 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 23 X false)).sum = (746878749896174483499888936960 : ℤ) := by decide +kernel
theorem trg78 : rows78.all targetCheck = true := by decide +kernel

def rows79 : List (List ℕ) := [[8,2,2,2,2,2,1,1,1,1,1],[8,2,2,2,2,2,2,1,1,1],[8,2,2,2,2,2,2,2,1],[8,3,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1],[8,3,2,2,2,2,1,1,1,1],[8,3,2,2,2,2,2,1,1],[8,3,2,2,2,2,2,2],[8,3,3,1,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1,1],[8,3,3,2,2,2,1,1,1],[8,3,3,2,2,2,2,1],[8,3,3,3,1,1,1,1,1,1]]
theorem src79 : rows79.all sourceCheck = true := by decide +kernel
theorem norm79 : (rows79.map (sourceTerm 23 X)).sum = (332383072357092556800 : ℤ) := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 23 X true)).sum = (1679661752676756562902988800 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 23 X false)).sum = (1687557254040431907740006400 : ℤ) := by decide +kernel
theorem trg79 : rows79.all targetCheck = true := by decide +kernel

def rows80 : List (List ℕ) := [[8,3,3,3,2,1,1,1,1],[8,3,3,3,2,2,1,1],[8,3,3,3,2,2,2],[8,3,3,3,3,1,1,1],[8,3,3,3,3,2,1],[8,3,3,3,3,3],[8,4,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,1,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1,1],[8,4,2,2,2,2,1,1,1],[8,4,2,2,2,2,2,1],[8,4,3,1,1,1,1,1,1,1,1],[8,4,3,2,1,1,1,1,1,1],[8,4,3,2,2,1,1,1,1],[8,4,3,2,2,2,1,1]]
theorem src80 : rows80.all sourceCheck = true := by decide +kernel
theorem norm80 : (rows80.map (sourceTerm 23 X)).sum = (783511023187436544000 : ℤ) := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 23 X true)).sum = (1021990612143132442011801600 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 23 X false)).sum = (1028580168105032608819353600 : ℤ) := by decide +kernel
theorem trg80 : rows80.all targetCheck = true := by decide +kernel

def rows81 : List (List ℕ) := [[8,4,3,2,2,2,2],[8,4,3,3,1,1,1,1,1],[8,4,3,3,2,1,1,1],[8,4,3,3,2,2,1],[8,4,3,3,3,1,1],[8,4,3,3,3,2],[8,4,4,1,1,1,1,1,1,1],[8,4,4,2,1,1,1,1,1],[8,4,4,2,2,1,1,1],[8,4,4,2,2,2,1],[8,4,4,3,1,1,1,1],[8,4,4,3,2,1,1],[8,4,4,3,2,2],[8,4,4,3,3,1],[8,4,4,4,1,1,1],[8,4,4,4,2,1]]
theorem src81 : rows81.all sourceCheck = true := by decide +kernel
theorem norm81 : (rows81.map (sourceTerm 23 X)).sum = (278268235731053568000 : ℤ) := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 23 X true)).sum = (97578219182764320000000 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 23 X false)).sum = (73449670226471675136000 : ℤ) := by decide +kernel
theorem trg81 : rows81.all targetCheck = true := by decide +kernel

def rows82 : List (List ℕ) := [[8,4,4,4,3],[8,5,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1],[8,5,2,2,1,1,1,1,1,1],[8,5,2,2,2,1,1,1,1],[8,5,2,2,2,2,1,1],[8,5,2,2,2,2,2],[8,5,3,1,1,1,1,1,1,1],[8,5,3,2,1,1,1,1,1],[8,5,3,2,2,1,1,1],[8,5,3,2,2,2,1],[8,5,3,3,1,1,1,1],[8,5,3,3,2,1,1],[8,5,3,3,2,2],[8,5,3,3,3,1],[8,5,4,1,1,1,1,1,1]]
theorem src82 : rows82.all sourceCheck = true := by decide +kernel
theorem norm82 : (rows82.map (sourceTerm 23 X)).sum = (326740767116462899200 : ℤ) := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 23 X true)).sum = (2943783867344141932830720 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 23 X false)).sum = (2088828949326172549816320 : ℤ) := by decide +kernel
theorem trg82 : rows82.all targetCheck = true := by decide +kernel

def rows83 : List (List ℕ) := [[8,5,4,2,1,1,1,1],[8,5,4,2,2,1,1],[8,5,4,2,2,2],[8,5,4,3,1,1,1],[8,5,4,3,2,1],[8,5,4,3,3],[8,5,4,4,1,1],[8,5,4,4,2],[8,5,5,1,1,1,1,1],[8,5,5,2,1,1,1],[8,5,5,2,2,1],[8,5,5,3,1,1],[8,5,5,3,2],[8,5,5,4,1],[8,5,5,5],[8,6,1,1,1,1,1,1,1,1,1]]
theorem src83 : rows83.all sourceCheck = true := by decide +kernel
theorem norm83 : (rows83.map (sourceTerm 23 X)).sum = (639632239551380275200 : ℤ) := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 23 X true)).sum = (51463809570840156632862720 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 23 X false)).sum = (51984214771288631670558720 : ℤ) := by decide +kernel
theorem trg83 : rows83.all targetCheck = true := by decide +kernel

def rows84 : List (List ℕ) := [[8,6,2,1,1,1,1,1,1,1],[8,6,2,2,1,1,1,1,1],[8,6,2,2,2,1,1,1],[8,6,2,2,2,2,1],[8,6,3,1,1,1,1,1,1],[8,6,3,2,1,1,1,1],[8,6,3,2,2,1,1],[8,6,3,2,2,2],[8,6,3,3,1,1,1],[8,6,3,3,2,1],[8,6,3,3,3],[8,6,4,1,1,1,1,1],[8,6,4,2,1,1,1],[8,6,4,2,2,1],[8,6,4,3,1,1],[8,6,4,3,2]]
theorem src84 : rows84.all sourceCheck = true := by decide +kernel
theorem norm84 : (rows84.map (sourceTerm 23 X)).sum = (430866945648082944000 : ℤ) := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 23 X true)).sum = (1086356413886149486080000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 23 X false)).sum = (1108761495059849799168000 : ℤ) := by decide +kernel
theorem trg84 : rows84.all targetCheck = true := by decide +kernel

def rows85 : List (List ℕ) := [[8,6,4,4,1],[8,6,5,1,1,1,1],[8,6,5,2,1,1],[8,6,5,2,2],[8,6,5,3,1],[8,6,5,4],[8,6,6,1,1,1],[8,6,6,2,1],[8,6,6,3],[8,7,1,1,1,1,1,1,1,1],[8,7,2,1,1,1,1,1,1],[8,7,2,2,1,1,1,1],[8,7,2,2,2,1,1],[8,7,2,2,2,2],[8,7,3,1,1,1,1,1],[8,7,3,2,1,1,1]]
theorem src85 : rows85.all sourceCheck = true := by decide +kernel
theorem norm85 : (rows85.map (sourceTerm 23 X)).sum = (471901892852662272000 : ℤ) := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 23 X true)).sum = (146519126020250919936000 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 23 X false)).sum = (139953534467518227456000 : ℤ) := by decide +kernel
theorem trg85 : rows85.all targetCheck = true := by decide +kernel

def rows86 : List (List ℕ) := [[8,7,3,2,2,1],[8,7,3,3,1,1],[8,7,3,3,2],[8,7,4,1,1,1,1],[8,7,4,2,1,1],[8,7,4,2,2],[8,7,4,3,1],[8,7,4,4],[8,7,5,1,1,1],[8,7,5,2,1],[8,7,5,3],[8,7,6,1,1],[8,7,6,2],[8,7,7,1],[8,8,1,1,1,1,1,1,1],[8,8,2,1,1,1,1,1]]
theorem src86 : rows86.all sourceCheck = true := by decide +kernel
theorem norm86 : (rows86.map (sourceTerm 23 X)).sum = (500113419055810560000 : ℤ) := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 23 X true)).sum = (115789079932421575680000 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 23 X false)).sum = (150053260848245314560000 : ℤ) := by decide +kernel
theorem trg86 : rows86.all targetCheck = true := by decide +kernel

def rows87 : List (List ℕ) := [[8,8,2,2,1,1,1],[8,8,2,2,2,1],[8,8,3,1,1,1,1],[8,8,3,2,1,1],[8,8,3,2,2],[8,8,3,3,1],[8,8,4,1,1,1],[8,8,4,2,1],[8,8,4,3],[8,8,5,1,1],[8,8,5,2],[8,8,6,1],[8,8,7],[9,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src87 : rows87.all sourceCheck = true := by decide +kernel
theorem norm87 : (rows87.map (sourceTerm 23 X)).sum = (743758418083000320000 : ℤ) := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 23 X true)).sum = (106113808786841856000000 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 23 X false)).sum = (249838711370880952320000 : ℤ) := by decide +kernel
theorem trg87 : rows87.all targetCheck = true := by decide +kernel

def rows88 : List (List ℕ) := [[9,2,2,2,1,1,1,1,1,1,1,1],[9,2,2,2,2,1,1,1,1,1,1],[9,2,2,2,2,2,1,1,1,1],[9,2,2,2,2,2,2,1,1],[9,2,2,2,2,2,2,2],[9,3,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1,1],[9,3,2,2,2,1,1,1,1,1],[9,3,2,2,2,2,1,1,1],[9,3,2,2,2,2,2,1],[9,3,3,1,1,1,1,1,1,1,1],[9,3,3,2,1,1,1,1,1,1],[9,3,3,2,2,1,1,1,1],[9,3,3,2,2,2,1,1],[9,3,3,2,2,2,2]]
theorem src88 : rows88.all sourceCheck = true := by decide +kernel
theorem norm88 : (rows88.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg88 : rows88.all targetCheck = true := by decide +kernel

def rows89 : List (List ℕ) := [[9,3,3,3,1,1,1,1,1],[9,3,3,3,2,1,1,1],[9,3,3,3,2,2,1],[9,3,3,3,3,1,1],[9,3,3,3,3,2],[9,4,1,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1,1],[9,4,2,2,1,1,1,1,1,1],[9,4,2,2,2,1,1,1,1],[9,4,2,2,2,2,1,1],[9,4,2,2,2,2,2],[9,4,3,1,1,1,1,1,1,1],[9,4,3,2,1,1,1,1,1],[9,4,3,2,2,1,1,1],[9,4,3,2,2,2,1],[9,4,3,3,1,1,1,1]]
theorem src89 : rows89.all sourceCheck = true := by decide +kernel
theorem norm89 : (rows89.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg89 : rows89.all targetCheck = true := by decide +kernel


#print axioms trg89
end
end KiwiLean.S0047.FiniteAtlas23
