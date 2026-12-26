import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows65 : List (List ℕ) := [[6,6,4,4,2,1,1],[6,6,4,4,2,2],[6,6,4,4,3,1],[6,6,4,4,4],[6,6,5,1,1,1,1,1,1,1],[6,6,5,2,1,1,1,1,1],[6,6,5,2,2,1,1,1],[6,6,5,2,2,2,1],[6,6,5,3,1,1,1,1],[6,6,5,3,2,1,1],[6,6,5,3,2,2],[6,6,5,3,3,1],[6,6,5,4,1,1,1],[6,6,5,4,2,1],[6,6,5,4,3],[6,6,5,5,1,1]]
theorem src65 : rows65.all sourceCheck = true := by decide +kernel
theorem norm65 : (rows65.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg65 : rows65.all targetCheck = true := by decide +kernel

def rows66 : List (List ℕ) := [[6,6,5,5,2],[6,6,6,1,1,1,1,1,1],[6,6,6,2,1,1,1,1],[6,6,6,2,2,1,1],[6,6,6,2,2,2],[6,6,6,3,1,1,1],[6,6,6,3,2,1],[6,6,6,3,3],[6,6,6,4,1,1],[6,6,6,4,2],[6,6,6,5,1],[6,6,6,6],[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src66 : rows66.all sourceCheck = true := by decide +kernel
theorem norm66 : (rows66.map (sourceTerm 24 X)).sum = (4088985638621808545280 : ℤ) := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 24 X true)).sum = (31861742833685505265494164841254400 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 24 X false)).sum = (31861797832734041031120388237524480 : ℤ) := by decide +kernel
theorem trg66 : rows66.all targetCheck = true := by decide +kernel

def rows67 : List (List ℕ) := [[7,2,2,2,2,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1,1,1],[7,2,2,2,2,2,2,2,1,1,1],[7,2,2,2,2,2,2,2,2,1],[7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1,1,1],[7,3,2,2,2,2,2,1,1,1,1],[7,3,2,2,2,2,2,2,1,1],[7,3,2,2,2,2,2,2,2],[7,3,3,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1,1,1]]
theorem src67 : rows67.all sourceCheck = true := by decide +kernel
theorem norm67 : (rows67.map (sourceTerm 24 X)).sum = (18842061212444710310400 : ℤ) := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 24 X true)).sum = (629519603378599532363449766400 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 24 X false)).sum = (740634462853446521587568140800 : ℤ) := by decide +kernel
theorem trg67 : rows67.all targetCheck = true := by decide +kernel

def rows68 : List (List ℕ) := [[7,3,3,2,2,2,1,1,1,1,1],[7,3,3,2,2,2,2,1,1,1],[7,3,3,2,2,2,2,2,1],[7,3,3,3,1,1,1,1,1,1,1,1],[7,3,3,3,2,1,1,1,1,1,1],[7,3,3,3,2,2,1,1,1,1],[7,3,3,3,2,2,2,1,1],[7,3,3,3,2,2,2,2],[7,3,3,3,3,1,1,1,1,1],[7,3,3,3,3,2,1,1,1],[7,3,3,3,3,2,2,1],[7,3,3,3,3,3,1,1],[7,3,3,3,3,3,2],[7,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1,1,1,1,1]]
theorem src68 : rows68.all sourceCheck = true := by decide +kernel
theorem norm68 : (rows68.map (sourceTerm 24 X)).sum = (11850050070730987315200 : ℤ) := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 24 X true)).sum = (505288187176452241069773619200 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 24 X false)).sum = (506555194530014798233514803200 : ℤ) := by decide +kernel
theorem trg68 : rows68.all targetCheck = true := by decide +kernel

def rows69 : List (List ℕ) := [[7,4,2,2,2,1,1,1,1,1,1,1],[7,4,2,2,2,2,1,1,1,1,1],[7,4,2,2,2,2,2,1,1,1],[7,4,2,2,2,2,2,2,1],[7,4,3,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1,1,1],[7,4,3,2,2,1,1,1,1,1,1],[7,4,3,2,2,2,1,1,1,1],[7,4,3,2,2,2,2,1,1],[7,4,3,2,2,2,2,2],[7,4,3,3,1,1,1,1,1,1,1],[7,4,3,3,2,1,1,1,1,1],[7,4,3,3,2,2,1,1,1],[7,4,3,3,2,2,2,1],[7,4,3,3,3,1,1,1,1],[7,4,3,3,3,2,1,1]]
theorem src69 : rows69.all sourceCheck = true := by decide +kernel
theorem norm69 : (rows69.map (sourceTerm 24 X)).sum = (6632822917125909504000 : ℤ) := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 24 X true)).sum = (1522457431729069498203340800 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 24 X false)).sum = (1603947670870617752820940800 : ℤ) := by decide +kernel
theorem trg69 : rows69.all targetCheck = true := by decide +kernel

def rows70 : List (List ℕ) := [[7,4,3,3,3,2,2],[7,4,3,3,3,3,1],[7,4,4,1,1,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1,1,1],[7,4,4,2,2,1,1,1,1,1],[7,4,4,2,2,2,1,1,1],[7,4,4,2,2,2,2,1],[7,4,4,3,1,1,1,1,1,1],[7,4,4,3,2,1,1,1,1],[7,4,4,3,2,2,1,1],[7,4,4,3,2,2,2],[7,4,4,3,3,1,1,1],[7,4,4,3,3,2,1],[7,4,4,3,3,3],[7,4,4,4,1,1,1,1,1],[7,4,4,4,2,1,1,1]]
theorem src70 : rows70.all sourceCheck = true := by decide +kernel
theorem norm70 : (rows70.map (sourceTerm 24 X)).sum = (20032015521521203200000 : ℤ) := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 24 X true)).sum = (93940517643777424908288000 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 24 X false)).sum = (109226102892039346397184000 : ℤ) := by decide +kernel
theorem trg70 : rows70.all targetCheck = true := by decide +kernel

def rows71 : List (List ℕ) := [[7,4,4,4,2,2,1],[7,4,4,4,3,1,1],[7,4,4,4,3,2],[7,4,4,4,4,1],[7,5,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1,1,1],[7,5,2,2,2,2,1,1,1,1],[7,5,2,2,2,2,2,1,1],[7,5,2,2,2,2,2,2],[7,5,3,1,1,1,1,1,1,1,1,1],[7,5,3,2,1,1,1,1,1,1,1],[7,5,3,2,2,1,1,1,1,1],[7,5,3,2,2,2,1,1,1],[7,5,3,2,2,2,2,1]]
theorem src71 : rows71.all sourceCheck = true := by decide +kernel
theorem norm71 : (rows71.map (sourceTerm 24 X)).sum = (10478178508990463631360 : ℤ) := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 24 X true)).sum = (31479975417957026803902259200 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 24 X false)).sum = (31355553033234385211617320960 : ℤ) := by decide +kernel
theorem trg71 : rows71.all targetCheck = true := by decide +kernel

def rows72 : List (List ℕ) := [[7,5,3,3,1,1,1,1,1,1],[7,5,3,3,2,1,1,1,1],[7,5,3,3,2,2,1,1],[7,5,3,3,2,2,2],[7,5,3,3,3,1,1,1],[7,5,3,3,3,2,1],[7,5,3,3,3,3],[7,5,4,1,1,1,1,1,1,1,1],[7,5,4,2,1,1,1,1,1,1],[7,5,4,2,2,1,1,1,1],[7,5,4,2,2,2,1,1],[7,5,4,2,2,2,2],[7,5,4,3,1,1,1,1,1],[7,5,4,3,2,1,1,1],[7,5,4,3,2,2,1],[7,5,4,3,3,1,1]]
theorem src72 : rows72.all sourceCheck = true := by decide +kernel
theorem norm72 : (rows72.map (sourceTerm 24 X)).sum = (6204484017332394393600 : ℤ) := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 24 X true)).sum = (4735904809301307113472000 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 24 X false)).sum = (3140466061987262840832000 : ℤ) := by decide +kernel
theorem trg72 : rows72.all targetCheck = true := by decide +kernel

def rows73 : List (List ℕ) := [[7,5,4,3,3,2],[7,5,4,4,1,1,1,1],[7,5,4,4,2,1,1],[7,5,4,4,2,2],[7,5,4,4,3,1],[7,5,4,4,4],[7,5,5,1,1,1,1,1,1,1],[7,5,5,2,1,1,1,1,1],[7,5,5,2,2,1,1,1],[7,5,5,2,2,2,1],[7,5,5,3,1,1,1,1],[7,5,5,3,2,1,1],[7,5,5,3,2,2],[7,5,5,3,3,1],[7,5,5,4,1,1,1],[7,5,5,4,2,1]]
theorem src73 : rows73.all sourceCheck = true := by decide +kernel
theorem norm73 : (rows73.map (sourceTerm 24 X)).sum = (12833152146053840240640 : ℤ) := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 24 X true)).sum = (663404956894056067891200 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 24 X false)).sum = (1156167609993050884669440 : ℤ) := by decide +kernel
theorem trg73 : rows73.all targetCheck = true := by decide +kernel

def rows74 : List (List ℕ) := [[7,5,5,4,3],[7,5,5,5,1,1],[7,5,5,5,2],[7,6,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1,1,1],[7,6,2,2,1,1,1,1,1,1,1],[7,6,2,2,2,1,1,1,1,1],[7,6,2,2,2,2,1,1,1],[7,6,2,2,2,2,2,1],[7,6,3,1,1,1,1,1,1,1,1],[7,6,3,2,1,1,1,1,1,1],[7,6,3,2,2,1,1,1,1],[7,6,3,2,2,2,1,1],[7,6,3,2,2,2,2],[7,6,3,3,1,1,1,1,1],[7,6,3,3,2,1,1,1]]
theorem src74 : rows74.all sourceCheck = true := by decide +kernel
theorem norm74 : (rows74.map (sourceTerm 24 X)).sum = (2127251663085392363520 : ℤ) := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 24 X true)).sum = (111680712311983099084800 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 24 X false)).sum = (60626672397933682360320 : ℤ) := by decide +kernel
theorem trg74 : rows74.all targetCheck = true := by decide +kernel

def rows75 : List (List ℕ) := [[7,6,3,3,2,2,1],[7,6,3,3,3,1,1],[7,6,3,3,3,2],[7,6,4,1,1,1,1,1,1,1],[7,6,4,2,1,1,1,1,1],[7,6,4,2,2,1,1,1],[7,6,4,2,2,2,1],[7,6,4,3,1,1,1,1],[7,6,4,3,2,1,1],[7,6,4,3,2,2],[7,6,4,3,3,1],[7,6,4,4,1,1,1],[7,6,4,4,2,1],[7,6,4,4,3],[7,6,5,1,1,1,1,1,1],[7,6,5,2,1,1,1,1]]
theorem src75 : rows75.all sourceCheck = true := by decide +kernel
theorem norm75 : (rows75.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg75 : rows75.all targetCheck = true := by decide +kernel

def rows76 : List (List ℕ) := [[7,6,5,2,2,1,1],[7,6,5,2,2,2],[7,6,5,3,1,1,1],[7,6,5,3,2,1],[7,6,5,3,3],[7,6,5,4,1,1],[7,6,5,4,2],[7,6,5,5,1],[7,6,6,1,1,1,1,1],[7,6,6,2,1,1,1],[7,6,6,2,2,1],[7,6,6,3,1,1],[7,6,6,3,2],[7,6,6,4,1],[7,6,6,5],[7,7,1,1,1,1,1,1,1,1,1,1]]
theorem src76 : rows76.all sourceCheck = true := by decide +kernel
theorem norm76 : (rows76.map (sourceTerm 24 X)).sum = (5881145382318351974400 : ℤ) := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 24 X true)).sum = (19803139759976912726999040000 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 24 X false)).sum = (19846330891664658703899033600 : ℤ) := by decide +kernel
theorem trg76 : rows76.all targetCheck = true := by decide +kernel

def rows77 : List (List ℕ) := [[7,7,2,1,1,1,1,1,1,1,1],[7,7,2,2,1,1,1,1,1,1],[7,7,2,2,2,1,1,1,1],[7,7,2,2,2,2,1,1],[7,7,2,2,2,2,2],[7,7,3,1,1,1,1,1,1,1],[7,7,3,2,1,1,1,1,1],[7,7,3,2,2,1,1,1],[7,7,3,2,2,2,1],[7,7,3,3,1,1,1,1],[7,7,3,3,2,1,1],[7,7,3,3,2,2],[7,7,3,3,3,1],[7,7,4,1,1,1,1,1,1],[7,7,4,2,1,1,1,1],[7,7,4,2,2,1,1]]
theorem src77 : rows77.all sourceCheck = true := by decide +kernel
theorem norm77 : (rows77.map (sourceTerm 24 X)).sum = (12545388297922461696000 : ℤ) := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 24 X true)).sum = (54032211084946764054528000 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 24 X false)).sum = (90946720323112178663424000 : ℤ) := by decide +kernel
theorem trg77 : rows77.all targetCheck = true := by decide +kernel

def rows78 : List (List ℕ) := [[7,7,4,2,2,2],[7,7,4,3,1,1,1],[7,7,4,3,2,1],[7,7,4,3,3],[7,7,4,4,1,1],[7,7,4,4,2],[7,7,5,1,1,1,1,1],[7,7,5,2,1,1,1],[7,7,5,2,2,1],[7,7,5,3,1,1],[7,7,5,3,2],[7,7,5,4,1],[7,7,5,5],[7,7,6,1,1,1,1],[7,7,6,2,1,1],[7,7,6,2,2]]
theorem src78 : rows78.all sourceCheck = true := by decide +kernel
theorem norm78 : (rows78.map (sourceTerm 24 X)).sum = (18655659426264750489600 : ℤ) := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 24 X true)).sum = (1025111602523541012480000 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 24 X false)).sum = (2637770958538752747110400 : ℤ) := by decide +kernel
theorem trg78 : rows78.all targetCheck = true := by decide +kernel

def rows79 : List (List ℕ) := [[7,7,6,3,1],[7,7,6,4],[7,7,7,1,1,1],[7,7,7,2,1],[7,7,7,3],[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1,1,1],[8,2,2,2,2,2,2,1,1,1,1],[8,2,2,2,2,2,2,2,1,1],[8,2,2,2,2,2,2,2,2],[8,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src79 : rows79.all sourceCheck = true := by decide +kernel
theorem norm79 : (rows79.map (sourceTerm 24 X)).sum = (27377511837412766515200 : ℤ) := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 24 X true)).sum = (166226649393224356195980212490240 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 24 X false)).sum = (166167992498995017573849246781440 : ℤ) := by decide +kernel
theorem trg79 : rows79.all targetCheck = true := by decide +kernel

def rows80 : List (List ℕ) := [[8,3,2,2,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1,1],[8,3,2,2,2,2,1,1,1,1,1],[8,3,2,2,2,2,2,1,1,1],[8,3,2,2,2,2,2,2,1],[8,3,3,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1,1,1],[8,3,3,2,2,2,1,1,1,1],[8,3,3,2,2,2,2,1,1],[8,3,3,2,2,2,2,2],[8,3,3,3,1,1,1,1,1,1,1],[8,3,3,3,2,1,1,1,1,1],[8,3,3,3,2,2,1,1,1],[8,3,3,3,2,2,2,1],[8,3,3,3,3,1,1,1,1]]
theorem src80 : rows80.all sourceCheck = true := by decide +kernel
theorem norm80 : (rows80.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 24 X true)).sum = (4316434602127719997685760000 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 24 X false)).sum = (4316434602127719997685760000 : ℤ) := by decide +kernel
theorem trg80 : rows80.all targetCheck = true := by decide +kernel

def rows81 : List (List ℕ) := [[8,3,3,3,3,2,1,1],[8,3,3,3,3,2,2],[8,3,3,3,3,3,1],[8,4,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1,1,1],[8,4,2,2,2,2,1,1,1,1],[8,4,2,2,2,2,2,1,1],[8,4,2,2,2,2,2,2],[8,4,3,1,1,1,1,1,1,1,1,1],[8,4,3,2,1,1,1,1,1,1,1],[8,4,3,2,2,1,1,1,1,1],[8,4,3,2,2,2,1,1,1],[8,4,3,2,2,2,2,1],[8,4,3,3,1,1,1,1,1,1]]
theorem src81 : rows81.all sourceCheck = true := by decide +kernel
theorem norm81 : (rows81.map (sourceTerm 24 X)).sum = (14209376343265706803200 : ℤ) := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 24 X true)).sum = (532022804255873482554562560000 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 24 X false)).sum = (533440786339920653967867494400 : ℤ) := by decide +kernel
theorem trg81 : rows81.all targetCheck = true := by decide +kernel

def rows82 : List (List ℕ) := [[8,4,3,3,2,1,1,1,1],[8,4,3,3,2,2,1,1],[8,4,3,3,2,2,2],[8,4,3,3,3,1,1,1],[8,4,3,3,3,2,1],[8,4,3,3,3,3],[8,4,4,1,1,1,1,1,1,1,1],[8,4,4,2,1,1,1,1,1,1],[8,4,4,2,2,1,1,1,1],[8,4,4,2,2,2,1,1],[8,4,4,2,2,2,2],[8,4,4,3,1,1,1,1,1],[8,4,4,3,2,1,1,1],[8,4,4,3,2,2,1],[8,4,4,3,3,1,1],[8,4,4,3,3,2]]
theorem src82 : rows82.all sourceCheck = true := by decide +kernel
theorem norm82 : (rows82.map (sourceTerm 24 X)).sum = (5816703766249119744000 : ℤ) := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 24 X true)).sum = (238869276213336909364224000 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 24 X false)).sum = (189450561015284388019200000 : ℤ) := by decide +kernel
theorem trg82 : rows82.all targetCheck = true := by decide +kernel

def rows83 : List (List ℕ) := [[8,4,4,4,1,1,1,1],[8,4,4,4,2,1,1],[8,4,4,4,2,2],[8,4,4,4,3,1],[8,4,4,4,4],[8,5,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1,1],[8,5,2,2,1,1,1,1,1,1,1],[8,5,2,2,2,1,1,1,1,1],[8,5,2,2,2,2,1,1,1],[8,5,2,2,2,2,2,1],[8,5,3,1,1,1,1,1,1,1,1],[8,5,3,2,1,1,1,1,1,1],[8,5,3,2,2,1,1,1,1],[8,5,3,2,2,2,1,1],[8,5,3,2,2,2,2]]
theorem src83 : rows83.all sourceCheck = true := by decide +kernel
theorem norm83 : (rows83.map (sourceTerm 24 X)).sum = (20857037790407557939200 : ℤ) := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 24 X true)).sum = (369715073911172033596231680 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 24 X false)).sum = (320164735016466103598714880 : ℤ) := by decide +kernel
theorem trg83 : rows83.all targetCheck = true := by decide +kernel

def rows84 : List (List ℕ) := [[8,5,3,3,1,1,1,1,1],[8,5,3,3,2,1,1,1],[8,5,3,3,2,2,1],[8,5,3,3,3,1,1],[8,5,3,3,3,2],[8,5,4,1,1,1,1,1,1,1],[8,5,4,2,1,1,1,1,1],[8,5,4,2,2,1,1,1],[8,5,4,2,2,2,1],[8,5,4,3,1,1,1,1],[8,5,4,3,2,1,1],[8,5,4,3,2,2],[8,5,4,3,3,1],[8,5,4,4,1,1,1],[8,5,4,4,2,1],[8,5,4,4,3]]
theorem src84 : rows84.all sourceCheck = true := by decide +kernel
theorem norm84 : (rows84.map (sourceTerm 24 X)).sum = (7866399379117857177600 : ℤ) := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 24 X true)).sum = (21542854863037692248064000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 24 X false)).sum = (21936396420708489835315200 : ℤ) := by decide +kernel
theorem trg84 : rows84.all targetCheck = true := by decide +kernel

def rows85 : List (List ℕ) := [[8,5,5,1,1,1,1,1,1],[8,5,5,2,1,1,1,1],[8,5,5,2,2,1,1],[8,5,5,2,2,2],[8,5,5,3,1,1,1],[8,5,5,3,2,1],[8,5,5,3,3],[8,5,5,4,1,1],[8,5,5,4,2],[8,5,5,5,1],[8,6,1,1,1,1,1,1,1,1,1,1],[8,6,2,1,1,1,1,1,1,1,1],[8,6,2,2,1,1,1,1,1,1],[8,6,2,2,2,1,1,1,1],[8,6,2,2,2,2,1,1],[8,6,2,2,2,2,2]]
theorem src85 : rows85.all sourceCheck = true := by decide +kernel
theorem norm85 : (rows85.map (sourceTerm 24 X)).sum = (3102242008666197196800 : ℤ) := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 24 X true)).sum = (1165202098455023667118080 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 24 X false)).sum = (544753696721784227758080 : ℤ) := by decide +kernel
theorem trg85 : rows85.all targetCheck = true := by decide +kernel

def rows86 : List (List ℕ) := [[8,6,3,1,1,1,1,1,1,1],[8,6,3,2,1,1,1,1,1],[8,6,3,2,2,1,1,1],[8,6,3,2,2,2,1],[8,6,3,3,1,1,1,1],[8,6,3,3,2,1,1],[8,6,3,3,2,2],[8,6,3,3,3,1],[8,6,4,1,1,1,1,1,1],[8,6,4,2,1,1,1,1],[8,6,4,2,2,1,1],[8,6,4,2,2,2],[8,6,4,3,1,1,1],[8,6,4,3,2,1],[8,6,4,3,3],[8,6,4,4,1,1]]
theorem src86 : rows86.all sourceCheck = true := by decide +kernel
theorem norm86 : (rows86.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg86 : rows86.all targetCheck = true := by decide +kernel

def rows87 : List (List ℕ) := [[8,6,4,4,2],[8,6,5,1,1,1,1,1],[8,6,5,2,1,1,1],[8,6,5,2,2,1],[8,6,5,3,1,1],[8,6,5,3,2],[8,6,5,4,1],[8,6,5,5],[8,6,6,1,1,1,1],[8,6,6,2,1,1],[8,6,6,2,2],[8,6,6,3,1],[8,6,6,4],[8,7,1,1,1,1,1,1,1,1,1],[8,7,2,1,1,1,1,1,1,1],[8,7,2,2,1,1,1,1,1]]
theorem src87 : rows87.all sourceCheck = true := by decide +kernel
theorem norm87 : (rows87.map (sourceTerm 24 X)).sum = (356124720382599168000 : ℤ) := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 24 X true)).sum = (1231390251902932273152000 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 24 X false)).sum = (846775553889725171712000 : ℤ) := by decide +kernel
theorem trg87 : rows87.all targetCheck = true := by decide +kernel

def rows88 : List (List ℕ) := [[8,7,2,2,2,1,1,1],[8,7,2,2,2,2,1],[8,7,3,1,1,1,1,1,1],[8,7,3,2,1,1,1,1],[8,7,3,2,2,1,1],[8,7,3,2,2,2],[8,7,3,3,1,1,1],[8,7,3,3,2,1],[8,7,3,3,3],[8,7,4,1,1,1,1,1],[8,7,4,2,1,1,1],[8,7,4,2,2,1],[8,7,4,3,1,1],[8,7,4,3,2],[8,7,4,4,1],[8,7,5,1,1,1,1]]
theorem src88 : rows88.all sourceCheck = true := by decide +kernel
theorem norm88 : (rows88.map (sourceTerm 24 X)).sum = (21327913809580105728000 : ℤ) := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 24 X true)).sum = (20672865253300805056512000 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 24 X false)).sum = (6714992101451964954624000 : ℤ) := by decide +kernel
theorem trg88 : rows88.all targetCheck = true := by decide +kernel

def rows89 : List (List ℕ) := [[8,7,5,2,1,1],[8,7,5,2,2],[8,7,5,3,1],[8,7,5,4],[8,7,6,1,1,1],[8,7,6,2,1],[8,7,6,3],[8,7,7,1,1],[8,7,7,2],[8,8,1,1,1,1,1,1,1,1],[8,8,2,1,1,1,1,1,1],[8,8,2,2,1,1,1,1],[8,8,2,2,2,1,1],[8,8,2,2,2,2],[8,8,3,1,1,1,1,1],[8,8,3,2,1,1,1]]
theorem src89 : rows89.all sourceCheck = true := by decide +kernel
theorem norm89 : (rows89.map (sourceTerm 24 X)).sum = (20111154348272891904000 : ℤ) := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 24 X true)).sum = (129810187571529215342592000 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 24 X false)).sum = (131019587121948522117120000 : ℤ) := by decide +kernel
theorem trg89 : rows89.all targetCheck = true := by decide +kernel


#print axioms trg89
end
end KiwiLean.S0047.FiniteAtlas24
