import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows40 : List (List ℕ) := [[4,4,4,4,4,2,1],[4,4,4,4,4,3]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem norm40 : (rows40.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 23 X true)).sum = (31173896747241376128000 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 23 X false)).sum = (31173896747241376128000 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem norm41 : (rows41.map (sourceTerm 23 X)).sum = (113885591047309154304 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 23 X true)).sum = (16060321298005781517435480156002304 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 23 X false)).sum = (16060315888327232263931720034932736 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by decide +kernel

def rows42 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem norm42 : (rows42.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 23 X true)).sum = (17424495430238300608512 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 23 X false)).sum = (17424495430238300608512 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem norm43 : (rows43.map (sourceTerm 23 X)).sum = (226983100672663695360 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 23 X true)).sum = (5961941155219533660081076469760 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 23 X false)).sum = (5951159232770346267269090672640 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[5,2,2,2,2,2,2,2,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1],[5,2,2,2,2,2,2,2,2,2],[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src44 : rows44.all sourceCheck = true := by decide +kernel
theorem norm44 : (rows44.map (sourceTerm 23 X)).sum = (167040578171107694592 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 23 X true)).sum = (13935224401586488742630399013888 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 23 X false)).sum = (13934865266563917602536957670400 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by decide +kernel

def rows45 : List (List ℕ) := [[5,3,2,2,2,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1],[5,3,2,2,2,2,2,2,2,1],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1],[5,3,3,2,2,2,2,2,1,1],[5,3,3,2,2,2,2,2,2],[5,3,3,3,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1]]
theorem src45 : rows45.all sourceCheck = true := by decide +kernel
theorem norm45 : (rows45.map (sourceTerm 23 X)).sum = (442117360340005109760 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 23 X true)).sum = (16135394986365822320197524480 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 23 X false)).sum = (16030022838290562366422277120 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by decide +kernel

def rows46 : List (List ℕ) := [[5,3,3,3,2,2,2,2,1],[5,3,3,3,3,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1],[5,3,3,3,3,2,2,1,1],[5,3,3,3,3,2,2,2],[5,3,3,3,3,3,1,1,1],[5,3,3,3,3,3,2,1],[5,3,3,3,3,3,3],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1],[5,4,2,2,2,2,2,2,1,1]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem norm46 : (rows46.map (sourceTerm 23 X)).sum = (210750786921685570560 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 23 X true)).sum = (919854351344193057573580800 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 23 X false)).sum = (998327802025298733537669120 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[5,4,2,2,2,2,2,2,2],[5,4,3,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1],[5,4,3,2,2,2,2,2,1],[5,4,3,3,1,1,1,1,1,1,1,1],[5,4,3,3,2,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1],[5,4,3,3,2,2,2,1,1],[5,4,3,3,2,2,2,2],[5,4,3,3,3,1,1,1,1,1],[5,4,3,3,3,2,1,1,1],[5,4,3,3,3,2,2,1],[5,4,3,3,3,3,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem norm47 : (rows47.map (sourceTerm 23 X)).sum = (394736956976550988800 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 23 X true)).sum = (214023866178235449143808000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 23 X false)).sum = (212109502795373734219468800 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by decide +kernel

def rows48 : List (List ℕ) := [[5,4,3,3,3,3,2],[5,4,4,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,1,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1,1],[5,4,4,2,2,2,1,1,1,1],[5,4,4,2,2,2,2,1,1],[5,4,4,2,2,2,2,2],[5,4,4,3,1,1,1,1,1,1,1],[5,4,4,3,2,1,1,1,1,1],[5,4,4,3,2,2,1,1,1],[5,4,4,3,2,2,2,1],[5,4,4,3,3,1,1,1,1],[5,4,4,3,3,2,1,1],[5,4,4,3,3,2,2],[5,4,4,3,3,3,1],[5,4,4,4,1,1,1,1,1,1]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem norm48 : (rows48.map (sourceTerm 23 X)).sum = (444271695068245524480 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 23 X true)).sum = (87708206966523202699960320 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 23 X false)).sum = (86725207009597536027648000 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[5,4,4,4,2,1,1,1,1],[5,4,4,4,2,2,1,1],[5,4,4,4,2,2,2],[5,4,4,4,3,1,1,1],[5,4,4,4,3,2,1],[5,4,4,4,3,3],[5,4,4,4,4,1,1],[5,4,4,4,4,2],[5,5,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1,1],[5,5,2,2,2,2,2,1,1,1],[5,5,2,2,2,2,2,2,1],[5,5,3,1,1,1,1,1,1,1,1,1,1]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem norm49 : (rows49.map (sourceTerm 23 X)).sum = (400786356513126076416 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 23 X true)).sum = (37503975587259533412644204544 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 23 X false)).sum = (37517611367985232558182248448 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[5,5,3,2,1,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1,1],[5,5,3,2,2,2,1,1,1,1],[5,5,3,2,2,2,2,1,1],[5,5,3,2,2,2,2,2],[5,5,3,3,1,1,1,1,1,1,1],[5,5,3,3,2,1,1,1,1,1],[5,5,3,3,2,2,1,1,1],[5,5,3,3,2,2,2,1],[5,5,3,3,3,1,1,1,1],[5,5,3,3,3,2,1,1],[5,5,3,3,3,2,2],[5,5,3,3,3,3,1],[5,5,4,1,1,1,1,1,1,1,1,1],[5,5,4,2,1,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1,1]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem norm50 : (rows50.map (sourceTerm 23 X)).sum = (345232140200526458880 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 23 X true)).sum = (1847396426418043692871680 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 23 X false)).sum = (2305153778144023493406720 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[5,5,4,2,2,2,1,1,1],[5,5,4,2,2,2,2,1],[5,5,4,3,1,1,1,1,1,1],[5,5,4,3,2,1,1,1,1],[5,5,4,3,2,2,1,1],[5,5,4,3,2,2,2],[5,5,4,3,3,1,1,1],[5,5,4,3,3,2,1],[5,5,4,3,3,3],[5,5,4,4,1,1,1,1,1],[5,5,4,4,2,1,1,1],[5,5,4,4,2,2,1],[5,5,4,4,3,1,1],[5,5,4,4,3,2],[5,5,4,4,4,1],[5,5,5,1,1,1,1,1,1,1,1]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem norm51 : (rows51.map (sourceTerm 23 X)).sum = (305269230991666765824 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 23 X true)).sum = (58714310494621870792704 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 23 X false)).sum = (90455416646624845111296 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel

def rows52 : List (List ℕ) := [[5,5,5,2,1,1,1,1,1,1],[5,5,5,2,2,1,1,1,1],[5,5,5,2,2,2,1,1],[5,5,5,2,2,2,2],[5,5,5,3,1,1,1,1,1],[5,5,5,3,2,1,1,1],[5,5,5,3,2,2,1],[5,5,5,3,3,1,1],[5,5,5,3,3,2],[5,5,5,4,1,1,1,1],[5,5,5,4,2,1,1],[5,5,5,4,2,2],[5,5,5,4,3,1],[5,5,5,4,4],[5,5,5,5,1,1,1],[5,5,5,5,2,1]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem norm52 : (rows52.map (sourceTerm 23 X)).sum = (308716166556851429376 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 23 X true)).sum = (54597951318215302373376 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 23 X false)).sum = (77673461459344032522240 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[5,5,5,5,3]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem norm53 : (rows53.map (sourceTerm 23 X)).sum = (20681613391107981312 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 23 X true)).sum = (1013399056164291084288 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 23 X false)).sum = (517040334777699532800 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src54 : rows54.all sourceCheck = true := by decide +kernel
theorem norm54 : (rows54.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 23 X true)).sum = (40915529096503501440 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 23 X false)).sum = (40915529096503501440 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by decide +kernel

def rows55 : List (List ℕ) := [[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src55 : rows55.all sourceCheck = true := by decide +kernel
theorem norm55 : (rows55.map (sourceTerm 23 X)).sum = (328805337897693296640 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 23 X true)).sum = (18237172309303239481859775705600 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 23 X false)).sum = (18239589470451161662089870389760 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by decide +kernel

def rows56 : List (List ℕ) := [[6,2,2,2,2,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1,1],[6,2,2,2,2,2,2,2,1,1,1],[6,2,2,2,2,2,2,2,2,1],[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1,1],[6,3,2,2,2,2,2,1,1,1,1]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem norm56 : (rows56.map (sourceTerm 23 X)).sum = (44865944228756851200 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 23 X true)).sum = (8639046217333964924436067200 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 23 X false)).sum = (8714158597589621521037616000 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[6,3,2,2,2,2,2,2,1,1],[6,3,2,2,2,2,2,2,2],[6,3,3,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1,1],[6,3,3,2,2,2,2,1,1,1],[6,3,3,2,2,2,2,2,1],[6,3,3,3,1,1,1,1,1,1,1,1],[6,3,3,3,2,1,1,1,1,1,1],[6,3,3,3,2,2,1,1,1,1],[6,3,3,3,2,2,2,1,1],[6,3,3,3,2,2,2,2],[6,3,3,3,3,1,1,1,1,1],[6,3,3,3,3,2,1,1,1],[6,3,3,3,3,2,2,1]]
theorem src57 : rows57.all sourceCheck = true := by decide +kernel
theorem norm57 : (rows57.map (sourceTerm 23 X)).sum = (393759171125191872000 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 23 X true)).sum = (71159911965466707717734400 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 23 X false)).sum = (82078851696962365595750400 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by decide +kernel

def rows58 : List (List ℕ) := [[6,3,3,3,3,3,1,1],[6,3,3,3,3,3,2],[6,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1,1],[6,4,2,2,2,2,2,1,1,1],[6,4,2,2,2,2,2,2,1],[6,4,3,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1,1],[6,4,3,2,2,2,1,1,1,1],[6,4,3,2,2,2,2,1,1],[6,4,3,2,2,2,2,2],[6,4,3,3,1,1,1,1,1,1,1]]
theorem src58 : rows58.all sourceCheck = true := by decide +kernel
theorem norm58 : (rows58.map (sourceTerm 23 X)).sum = (552817679371692134400 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 23 X true)).sum = (157790569265100155807642419200 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 23 X false)).sum = (157843572901002736791102259200 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by decide +kernel

def rows59 : List (List ℕ) := [[6,4,3,3,2,1,1,1,1,1],[6,4,3,3,2,2,1,1,1],[6,4,3,3,2,2,2,1],[6,4,3,3,3,1,1,1,1],[6,4,3,3,3,2,1,1],[6,4,3,3,3,2,2],[6,4,3,3,3,3,1],[6,4,4,1,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1,1],[6,4,4,2,2,1,1,1,1,1],[6,4,4,2,2,2,1,1,1],[6,4,4,2,2,2,2,1],[6,4,4,3,1,1,1,1,1,1],[6,4,4,3,2,1,1,1,1],[6,4,4,3,2,2,1,1],[6,4,4,3,2,2,2]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem norm59 : (rows59.map (sourceTerm 23 X)).sum = (76726802325229056000 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 23 X true)).sum = (1628714028746974321152000 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 23 X false)).sum = (1943754706541731539456000 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[6,4,4,3,3,1,1,1],[6,4,4,3,3,2,1],[6,4,4,3,3,3],[6,4,4,4,1,1,1,1,1],[6,4,4,4,2,1,1,1],[6,4,4,4,2,2,1],[6,4,4,4,3,1,1],[6,4,4,4,3,2],[6,4,4,4,4,1],[6,5,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1,1],[6,5,2,2,2,2,1,1,1,1],[6,5,2,2,2,2,2,1,1],[6,5,2,2,2,2,2,2]]
theorem src60 : rows60.all sourceCheck = true := by decide +kernel
theorem norm60 : (rows60.map (sourceTerm 23 X)).sum = (643846870587183943680 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 23 X true)).sum = (484813022894907060294420480 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 23 X false)).sum = (470569048551430020499507200 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by decide +kernel

def rows61 : List (List ℕ) := [[6,5,3,1,1,1,1,1,1,1,1,1],[6,5,3,2,1,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1,1],[6,5,3,2,2,2,1,1,1],[6,5,3,2,2,2,2,1],[6,5,3,3,1,1,1,1,1,1],[6,5,3,3,2,1,1,1,1],[6,5,3,3,2,2,1,1],[6,5,3,3,2,2,2],[6,5,3,3,3,1,1,1],[6,5,3,3,3,2,1],[6,5,3,3,3,3],[6,5,4,1,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1,1],[6,5,4,2,2,1,1,1,1],[6,5,4,2,2,2,1,1]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem norm61 : (rows61.map (sourceTerm 23 X)).sum = (429221273286232627200 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 23 X true)).sum = (3494372370228155633817600 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 23 X false)).sum = (3218204610857136470169600 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel

def rows62 : List (List ℕ) := [[6,5,4,2,2,2,2],[6,5,4,3,1,1,1,1,1],[6,5,4,3,2,1,1,1],[6,5,4,3,2,2,1],[6,5,4,3,3,1,1],[6,5,4,3,3,2],[6,5,4,4,1,1,1,1],[6,5,4,4,2,1,1],[6,5,4,4,2,2],[6,5,4,4,3,1],[6,5,4,4,4],[6,5,5,1,1,1,1,1,1,1],[6,5,5,2,1,1,1,1,1],[6,5,5,2,2,1,1,1],[6,5,5,2,2,2,1],[6,5,5,3,1,1,1,1]]
theorem src62 : rows62.all sourceCheck = true := by decide +kernel
theorem norm62 : (rows62.map (sourceTerm 23 X)).sum = (278477684940743608320 : ℤ) := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 23 X true)).sum = (116142189927590647941120 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 23 X false)).sum = (105964394559806848665600 : ℤ) := by decide +kernel
theorem trg62 : rows62.all targetCheck = true := by decide +kernel

def rows63 : List (List ℕ) := [[6,5,5,3,2,1,1],[6,5,5,3,2,2],[6,5,5,3,3,1],[6,5,5,4,1,1,1],[6,5,5,4,2,1],[6,5,5,4,3],[6,5,5,5,1,1],[6,5,5,5,2],[6,6,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1,1],[6,6,2,2,2,1,1,1,1,1],[6,6,2,2,2,2,1,1,1],[6,6,2,2,2,2,2,1],[6,6,3,1,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1,1]]
theorem src63 : rows63.all sourceCheck = true := by decide +kernel
theorem norm63 : (rows63.map (sourceTerm 23 X)).sum = (632502417474584616960 : ℤ) := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 23 X true)).sum = (304218510189376753789378560 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 23 X false)).sum = (309403496536691312518963200 : ℤ) := by decide +kernel
theorem trg63 : rows63.all targetCheck = true := by decide +kernel

def rows64 : List (List ℕ) := [[6,6,3,2,2,1,1,1,1],[6,6,3,2,2,2,1,1],[6,6,3,2,2,2,2],[6,6,3,3,1,1,1,1,1],[6,6,3,3,2,1,1,1],[6,6,3,3,2,2,1],[6,6,3,3,3,1,1],[6,6,3,3,3,2],[6,6,4,1,1,1,1,1,1,1],[6,6,4,2,1,1,1,1,1],[6,6,4,2,2,1,1,1],[6,6,4,2,2,2,1],[6,6,4,3,1,1,1,1],[6,6,4,3,2,1,1],[6,6,4,3,2,2],[6,6,4,3,3,1]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem norm64 : (rows64.map (sourceTerm 23 X)).sum = (350079393339067392000 : ℤ) := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 23 X true)).sum = (15678433864900147461120000 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 23 X false)).sum = (17074011901854288116736000 : ℤ) := by decide +kernel
theorem trg64 : rows64.all targetCheck = true := by decide +kernel


#print axioms trg64
end
end KiwiLean.S0047.FiniteAtlas23
