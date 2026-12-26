import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows40 : List (List ℕ) := [[4,4,4,3,3,1,1,1,1],[4,4,4,3,3,2,1,1],[4,4,4,3,3,2,2],[4,4,4,3,3,3,1],[4,4,4,4,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1],[4,4,4,4,2,2,1,1],[4,4,4,4,2,2,2],[4,4,4,4,3,1,1,1],[4,4,4,4,3,2,1],[4,4,4,4,3,3],[4,4,4,4,4,1,1],[4,4,4,4,4,2]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem norm40 : (rows40.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 22 X true)).sum = (260185353652224000000 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 22 X false)).sum = (260185353652224000000 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem norm41 : (rows41.map (sourceTerm 22 X)).sum = (15488474924482560000 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 22 X true)).sum = (379567847024298886046664130560000 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 22 X false)).sum = (379567540327713821412804034560000 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by decide +kernel

def rows42 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem norm42 : (rows42.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 22 X true)).sum = (2106432589729628160000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 22 X false)).sum = (2106432589729628160000 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem norm43 : (rows43.map (sourceTerm 22 X)).sum = (7429361873117184000 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 22 X true)).sum = (2823723610537048547328000000 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 22 X false)).sum = (2676610358470331316633600000 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[5,2,2,2,2,2,2,1,1,1,1,1],[5,2,2,2,2,2,2,2,1,1,1],[5,2,2,2,2,2,2,2,2,1],[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src44 : rows44.all sourceCheck = true := by decide +kernel
theorem norm44 : (rows44.map (sourceTerm 22 X)).sum = (2418760139507712000 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 22 X true)).sum = (5172734883339998690107392000 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 22 X false)).sum = (5152347241623458969444352000 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by decide +kernel

def rows45 : List (List ℕ) := [[5,3,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1],[5,3,2,2,2,2,2,2,1,1],[5,3,2,2,2,2,2,2,2],[5,3,3,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1],[5,3,3,2,2,2,2,2,1],[5,3,3,3,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1]]
theorem src45 : rows45.all sourceCheck = true := by decide +kernel
theorem norm45 : (rows45.map (sourceTerm 22 X)).sum = (10383460573847961600 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 22 X true)).sum = (7974343643078727910195200 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 22 X false)).sum = (8865525851243635308134400 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by decide +kernel

def rows46 : List (List ℕ) := [[5,3,3,3,2,2,2,1,1],[5,3,3,3,2,2,2,2],[5,3,3,3,3,1,1,1,1,1],[5,3,3,3,3,2,1,1,1],[5,3,3,3,3,2,2,1],[5,3,3,3,3,3,1,1],[5,3,3,3,3,3,2],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem norm46 : (rows46.map (sourceTerm 22 X)).sum = (10050938936207769600 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 22 X true)).sum = (50965633704121999685222400 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 22 X false)).sum = (51621372255764869189632000 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[5,4,2,2,2,2,2,2,1],[5,4,3,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1],[5,4,3,2,2,2,2,1,1],[5,4,3,2,2,2,2,2],[5,4,3,3,1,1,1,1,1,1,1],[5,4,3,3,2,1,1,1,1,1],[5,4,3,3,2,2,1,1,1],[5,4,3,3,2,2,2,1],[5,4,3,3,3,1,1,1,1],[5,4,3,3,3,2,1,1],[5,4,3,3,3,2,2],[5,4,3,3,3,3,1],[5,4,4,1,1,1,1,1,1,1,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem norm47 : (rows47.map (sourceTerm 22 X)).sum = (18673874524982476800 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 22 X true)).sum = (1021449075368355938304000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 22 X false)).sum = (997512260716103240908800 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by decide +kernel

def rows48 : List (List ℕ) := [[5,4,4,2,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1],[5,4,4,2,2,2,1,1,1],[5,4,4,2,2,2,2,1],[5,4,4,3,1,1,1,1,1,1],[5,4,4,3,2,1,1,1,1],[5,4,4,3,2,2,1,1],[5,4,4,3,2,2,2],[5,4,4,3,3,1,1,1],[5,4,4,3,3,2,1],[5,4,4,3,3,3],[5,4,4,4,1,1,1,1,1],[5,4,4,4,2,1,1,1],[5,4,4,4,2,2,1],[5,4,4,4,3,1,1],[5,4,4,4,3,2]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem norm48 : (rows48.map (sourceTerm 22 X)).sum = (24977793950613504000 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 22 X true)).sum = (121994618319925198848000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 22 X false)).sum = (166934665195869015244800 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[5,4,4,4,4,1],[5,5,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1],[5,5,2,2,2,2,2,1,1],[5,5,2,2,2,2,2,2],[5,5,3,1,1,1,1,1,1,1,1,1],[5,5,3,2,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1],[5,5,3,2,2,2,1,1,1],[5,5,3,2,2,2,2,1],[5,5,3,3,1,1,1,1,1,1]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem norm49 : (rows49.map (sourceTerm 22 X)).sum = (24296581388324044800 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 22 X true)).sum = (15732336068931799321804800 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 22 X false)).sum = (15930105700015675116748800 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[5,5,3,3,2,1,1,1,1],[5,5,3,3,2,2,1,1],[5,5,3,3,2,2,2],[5,5,3,3,3,1,1,1],[5,5,3,3,3,2,1],[5,5,3,3,3,3],[5,5,4,1,1,1,1,1,1,1,1],[5,5,4,2,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1],[5,5,4,2,2,2,1,1],[5,5,4,2,2,2,2],[5,5,4,3,1,1,1,1,1],[5,5,4,3,2,1,1,1],[5,5,4,3,2,2,1],[5,5,4,3,3,1,1],[5,5,4,3,3,2]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem norm50 : (rows50.map (sourceTerm 22 X)).sum = (21231124858021478400 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 22 X true)).sum = (25534798755712185139200 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 22 X false)).sum = (14564551652602734182400 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[5,5,4,4,1,1,1,1],[5,5,4,4,2,1,1],[5,5,4,4,2,2],[5,5,4,4,3,1],[5,5,4,4,4],[5,5,5,1,1,1,1,1,1,1],[5,5,5,2,1,1,1,1,1],[5,5,5,2,2,1,1,1],[5,5,5,2,2,2,1],[5,5,5,3,1,1,1,1],[5,5,5,3,2,1,1],[5,5,5,3,2,2],[5,5,5,3,3,1],[5,5,5,4,1,1,1],[5,5,5,4,2,1],[5,5,5,4,3]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem norm51 : (rows51.map (sourceTerm 22 X)).sum = (11240007277776076800 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 22 X true)).sum = (475826974759187251200 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 22 X false)).sum = (1734707789870107852800 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel

def rows52 : List (List ℕ) := [[5,5,5,5,1,1],[5,5,5,5,2]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem norm52 : (rows52.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 22 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 22 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem norm53 : (rows53.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 22 X true)).sum = (19198519378182144000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 22 X false)).sum = (19198519378182144000 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src54 : rows54.all sourceCheck = true := by decide +kernel
theorem norm54 : (rows54.map (sourceTerm 22 X)).sum = (5759555813454643200 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 22 X true)).sum = (30891549793144577843213107200 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 22 X false)).sum = (30857814462069546230690611200 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by decide +kernel

def rows55 : List (List ℕ) := [[6,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1],[6,2,2,2,2,2,2,2,1,1],[6,2,2,2,2,2,2,2,2],[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src55 : rows55.all sourceCheck = true := by decide +kernel
theorem norm55 : (rows55.map (sourceTerm 22 X)).sum = (2925089097567436800 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 22 X true)).sum = (900572252604328854027878400 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 22 X false)).sum = (885775469916875545457049600 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by decide +kernel

def rows56 : List (List ℕ) := [[6,3,2,2,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1],[6,3,2,2,2,2,2,1,1,1],[6,3,2,2,2,2,2,2,1],[6,3,3,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1],[6,3,3,2,2,2,2,1,1],[6,3,3,2,2,2,2,2],[6,3,3,3,1,1,1,1,1,1,1],[6,3,3,3,2,1,1,1,1,1],[6,3,3,3,2,2,1,1,1],[6,3,3,3,2,2,2,1],[6,3,3,3,3,1,1,1,1]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem norm56 : (rows56.map (sourceTerm 22 X)).sum = (23634191277785088000 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 22 X true)).sum = (10691174474025567646924800 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 22 X false)).sum = (11070757295070549505228800 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[6,3,3,3,3,2,1,1],[6,3,3,3,3,2,2],[6,3,3,3,3,3,1],[6,4,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1],[6,4,2,2,2,2,2,1,1],[6,4,2,2,2,2,2,2],[6,4,3,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1],[6,4,3,2,2,2,1,1,1],[6,4,3,2,2,2,2,1],[6,4,3,3,1,1,1,1,1,1]]
theorem src57 : rows57.all sourceCheck = true := by decide +kernel
theorem norm57 : (rows57.map (sourceTerm 22 X)).sum = (34079050088526643200 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 22 X true)).sum = (1576185753855910065271603200 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 22 X false)).sum = (1575620498643180489916416000 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by decide +kernel

def rows58 : List (List ℕ) := [[6,4,3,3,2,1,1,1,1],[6,4,3,3,2,2,1,1],[6,4,3,3,2,2,2],[6,4,3,3,3,1,1,1],[6,4,3,3,3,2,1],[6,4,3,3,3,3],[6,4,4,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1],[6,4,4,2,2,1,1,1,1],[6,4,4,2,2,2,1,1],[6,4,4,2,2,2,2],[6,4,4,3,1,1,1,1,1],[6,4,4,3,2,1,1,1],[6,4,4,3,2,2,1],[6,4,4,3,3,1,1],[6,4,4,3,3,2]]
theorem src58 : rows58.all sourceCheck = true := by decide +kernel
theorem norm58 : (rows58.map (sourceTerm 22 X)).sum = (6938276097392640000 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 22 X true)).sum = (125743600171216355328000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 22 X false)).sum = (123893393211911651328000 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by decide +kernel

def rows59 : List (List ℕ) := [[6,4,4,4,1,1,1,1],[6,4,4,4,2,1,1],[6,4,4,4,2,2],[6,4,4,4,3,1],[6,4,4,4,4],[6,5,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1],[6,5,2,2,2,2,1,1,1],[6,5,2,2,2,2,2,1],[6,5,3,1,1,1,1,1,1,1,1],[6,5,3,2,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1],[6,5,3,2,2,2,1,1],[6,5,3,2,2,2,2]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem norm59 : (rows59.map (sourceTerm 22 X)).sum = (19162857792798720000 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 22 X true)).sum = (4601182128325057039564800 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 22 X false)).sum = (4538950893016347141734400 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[6,5,3,3,1,1,1,1,1],[6,5,3,3,2,1,1,1],[6,5,3,3,2,2,1],[6,5,3,3,3,1,1],[6,5,3,3,3,2],[6,5,4,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1],[6,5,4,2,2,1,1,1],[6,5,4,2,2,2,1],[6,5,4,3,1,1,1,1],[6,5,4,3,2,1,1],[6,5,4,3,2,2],[6,5,4,3,3,1],[6,5,4,4,1,1,1],[6,5,4,4,2,1],[6,5,4,4,3]]
theorem src60 : rows60.all sourceCheck = true := by decide +kernel
theorem norm60 : (rows60.map (sourceTerm 22 X)).sum = (21753147535825305600 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 22 X true)).sum = (1436652664490115072000 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 22 X false)).sum = (1570713374455735910400 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by decide +kernel

def rows61 : List (List ℕ) := [[6,5,5,1,1,1,1,1,1],[6,5,5,2,1,1,1,1],[6,5,5,2,2,1,1],[6,5,5,2,2,2],[6,5,5,3,1,1,1],[6,5,5,3,2,1],[6,5,5,3,3],[6,5,5,4,1,1],[6,5,5,4,2],[6,5,5,5,1],[6,6,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1],[6,6,2,2,2,1,1,1,1],[6,6,2,2,2,2,1,1],[6,6,2,2,2,2,2]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem norm61 : (rows61.map (sourceTerm 22 X)).sum = (30131941908676608000 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 22 X true)).sum = (24066468715492832890060800 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 22 X false)).sum = (24006707242159514871398400 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel

def rows62 : List (List ℕ) := [[6,6,3,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1],[6,6,3,2,2,1,1,1],[6,6,3,2,2,2,1],[6,6,3,3,1,1,1,1],[6,6,3,3,2,1,1],[6,6,3,3,2,2],[6,6,3,3,3,1],[6,6,4,1,1,1,1,1,1],[6,6,4,2,1,1,1,1],[6,6,4,2,2,1,1],[6,6,4,2,2,2],[6,6,4,3,1,1,1],[6,6,4,3,2,1],[6,6,4,3,3],[6,6,4,4,1,1]]
theorem src62 : rows62.all sourceCheck = true := by decide +kernel
theorem norm62 : (rows62.map (sourceTerm 22 X)).sum = (23391902271209472000 : ℤ) := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 22 X true)).sum = (163177108516372414464000 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 22 X false)).sum = (175198167446254977024000 : ℤ) := by decide +kernel
theorem trg62 : rows62.all targetCheck = true := by decide +kernel

def rows63 : List (List ℕ) := [[6,6,4,4,2],[6,6,5,1,1,1,1,1],[6,6,5,2,1,1,1],[6,6,5,2,2,1],[6,6,5,3,1,1],[6,6,5,3,2],[6,6,5,4,1],[6,6,5,5],[6,6,6,1,1,1,1],[6,6,6,2,1,1],[6,6,6,2,2],[6,6,6,3,1],[6,6,6,4]]
theorem src63 : rows63.all sourceCheck = true := by decide +kernel
theorem norm63 : (rows63.map (sourceTerm 22 X)).sum = (19982235160490803200 : ℤ) := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 22 X true)).sum = (12518870328047488204800 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 22 X false)).sum = (13158301853183193907200 : ℤ) := by decide +kernel
theorem trg63 : rows63.all targetCheck = true := by decide +kernel

def rows64 : List (List ℕ) := [[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem norm64 : (rows64.map (sourceTerm 22 X)).sum = (20985044083660800000 : ℤ) := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 22 X true)).sum = (3586317450064770582582220800000 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 22 X false)).sum = (3586352150933667324081100800000 : ℤ) := by decide +kernel
theorem trg64 : rows64.all targetCheck = true := by decide +kernel


#print axioms trg64
end
end KiwiLean.S0047.FiniteAtlas22
