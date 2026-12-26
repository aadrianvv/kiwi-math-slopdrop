import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows90 : List (List ℕ) := [[9,4,3,3,2,1,1],[9,4,3,3,2,2],[9,4,3,3,3,1],[9,4,4,1,1,1,1,1,1],[9,4,4,2,1,1,1,1],[9,4,4,2,2,1,1],[9,4,4,2,2,2],[9,4,4,3,1,1,1],[9,4,4,3,2,1],[9,4,4,3,3],[9,4,4,4,1,1],[9,4,4,4,2],[9,5,1,1,1,1,1,1,1,1,1],[9,5,2,1,1,1,1,1,1,1],[9,5,2,2,1,1,1,1,1],[9,5,2,2,2,1,1,1]]
theorem src90 : rows90.all sourceCheck = true := by decide +kernel
theorem norm90 : (rows90.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos90 : (rows90.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg90 : (rows90.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg90 : rows90.all targetCheck = true := by decide +kernel

def rows91 : List (List ℕ) := [[9,5,2,2,2,2,1],[9,5,3,1,1,1,1,1,1],[9,5,3,2,1,1,1,1],[9,5,3,2,2,1,1],[9,5,3,2,2,2],[9,5,3,3,1,1,1],[9,5,3,3,2,1],[9,5,3,3,3],[9,5,4,1,1,1,1,1],[9,5,4,2,1,1,1],[9,5,4,2,2,1],[9,5,4,3,1,1],[9,5,4,3,2],[9,5,4,4,1],[9,5,5,1,1,1,1],[9,5,5,2,1,1]]
theorem src91 : rows91.all sourceCheck = true := by decide +kernel
theorem norm91 : (rows91.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos91 : (rows91.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg91 : (rows91.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg91 : rows91.all targetCheck = true := by decide +kernel

def rows92 : List (List ℕ) := [[9,5,5,2,2],[9,5,5,3,1],[9,5,5,4],[9,6,1,1,1,1,1,1,1,1],[9,6,2,1,1,1,1,1,1],[9,6,2,2,1,1,1,1],[9,6,2,2,2,1,1],[9,6,2,2,2,2],[9,6,3,1,1,1,1,1],[9,6,3,2,1,1,1],[9,6,3,2,2,1],[9,6,3,3,1,1],[9,6,3,3,2],[9,6,4,1,1,1,1],[9,6,4,2,1,1],[9,6,4,2,2]]
theorem src92 : rows92.all sourceCheck = true := by decide +kernel
theorem norm92 : (rows92.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos92 : (rows92.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg92 : (rows92.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg92 : rows92.all targetCheck = true := by decide +kernel

def rows93 : List (List ℕ) := [[9,6,4,3,1],[9,6,4,4],[9,6,5,1,1,1],[9,6,5,2,1],[9,6,5,3],[9,6,6,1,1],[9,6,6,2],[9,7,1,1,1,1,1,1,1],[9,7,2,1,1,1,1,1],[9,7,2,2,1,1,1],[9,7,2,2,2,1],[9,7,3,1,1,1,1],[9,7,3,2,1,1],[9,7,3,2,2],[9,7,3,3,1],[9,7,4,1,1,1]]
theorem src93 : rows93.all sourceCheck = true := by decide +kernel
theorem norm93 : (rows93.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos93 : (rows93.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg93 : (rows93.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg93 : rows93.all targetCheck = true := by decide +kernel

def rows94 : List (List ℕ) := [[9,7,4,2,1],[9,7,4,3],[9,7,5,1,1],[9,7,5,2],[9,7,6,1],[9,7,7],[9,8,1,1,1,1,1,1],[9,8,2,1,1,1,1],[9,8,2,2,1,1],[9,8,2,2,2],[9,8,3,1,1,1],[9,8,3,2,1],[9,8,3,3],[9,8,4,1,1],[9,8,4,2],[9,8,5,1]]
theorem src94 : rows94.all sourceCheck = true := by decide +kernel
theorem norm94 : (rows94.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos94 : (rows94.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg94 : (rows94.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg94 : rows94.all targetCheck = true := by decide +kernel

def rows95 : List (List ℕ) := [[9,8,6],[9,9,1,1,1,1,1],[9,9,2,1,1,1],[9,9,2,2,1],[9,9,3,1,1],[9,9,3,2],[9,9,4,1],[9,9,5],[10,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1,1,1,1,1],[10,2,2,1,1,1,1,1,1,1,1,1],[10,2,2,2,1,1,1,1,1,1,1],[10,2,2,2,2,1,1,1,1,1],[10,2,2,2,2,2,1,1,1],[10,2,2,2,2,2,2,1],[10,3,1,1,1,1,1,1,1,1,1,1]]
theorem src95 : rows95.all sourceCheck = true := by decide +kernel
theorem norm95 : (rows95.map (sourceTerm 23 X)).sum = (701355639304935014400 : ℤ) := by decide +kernel
theorem pos95 : (rows95.map (finiteEnergyTerm 23 X true)).sum = (14874571684143604605958410240 : ℤ) := by decide +kernel
theorem neg95 : (rows95.map (finiteEnergyTerm 23 X false)).sum = (14947153576543993720728637440 : ℤ) := by decide +kernel
theorem trg95 : rows95.all targetCheck = true := by decide +kernel

def rows96 : List (List ℕ) := [[10,3,2,1,1,1,1,1,1,1,1],[10,3,2,2,1,1,1,1,1,1],[10,3,2,2,2,1,1,1,1],[10,3,2,2,2,2,1,1],[10,3,2,2,2,2,2],[10,3,3,1,1,1,1,1,1,1],[10,3,3,2,1,1,1,1,1],[10,3,3,2,2,1,1,1],[10,3,3,2,2,2,1],[10,3,3,3,1,1,1,1],[10,3,3,3,2,1,1],[10,3,3,3,2,2],[10,3,3,3,3,1],[10,4,1,1,1,1,1,1,1,1,1],[10,4,2,1,1,1,1,1,1,1],[10,4,2,2,1,1,1,1,1]]
theorem src96 : rows96.all sourceCheck = true := by decide +kernel
theorem norm96 : (rows96.map (sourceTerm 23 X)).sum = (695371376170933862400 : ℤ) := by decide +kernel
theorem pos96 : (rows96.map (finiteEnergyTerm 23 X true)).sum = (30327124411419683220172800 : ℤ) := by decide +kernel
theorem neg96 : (rows96.map (finiteEnergyTerm 23 X false)).sum = (31528352731423495262515200 : ℤ) := by decide +kernel
theorem trg96 : rows96.all targetCheck = true := by decide +kernel

def rows97 : List (List ℕ) := [[10,4,2,2,2,1,1,1],[10,4,2,2,2,2,1],[10,4,3,1,1,1,1,1,1],[10,4,3,2,1,1,1,1],[10,4,3,2,2,1,1],[10,4,3,2,2,2],[10,4,3,3,1,1,1],[10,4,3,3,2,1],[10,4,3,3,3],[10,4,4,1,1,1,1,1],[10,4,4,2,1,1,1],[10,4,4,2,2,1],[10,4,4,3,1,1],[10,4,4,3,2],[10,4,4,4,1],[10,5,1,1,1,1,1,1,1,1]]
theorem src97 : rows97.all sourceCheck = true := by decide +kernel
theorem norm97 : (rows97.map (sourceTerm 23 X)).sum = (628347629070120960000 : ℤ) := by decide +kernel
theorem pos97 : (rows97.map (finiteEnergyTerm 23 X true)).sum = (477739165386197687132160 : ℤ) := by decide +kernel
theorem neg97 : (rows97.map (finiteEnergyTerm 23 X false)).sum = (466967491744995613532160 : ℤ) := by decide +kernel
theorem trg97 : rows97.all targetCheck = true := by decide +kernel

def rows98 : List (List ℕ) := [[10,5,2,1,1,1,1,1,1],[10,5,2,2,1,1,1,1],[10,5,2,2,2,1,1],[10,5,2,2,2,2],[10,5,3,1,1,1,1,1],[10,5,3,2,1,1,1],[10,5,3,2,2,1],[10,5,3,3,1,1],[10,5,3,3,2],[10,5,4,1,1,1,1],[10,5,4,2,1,1],[10,5,4,2,2],[10,5,4,3,1],[10,5,4,4],[10,5,5,1,1,1],[10,5,5,2,1]]
theorem src98 : rows98.all sourceCheck = true := by decide +kernel
theorem norm98 : (rows98.map (sourceTerm 23 X)).sum = (603213723907316121600 : ℤ) := by decide +kernel
theorem pos98 : (rows98.map (finiteEnergyTerm 23 X true)).sum = (51767586352253045514240 : ℤ) := by decide +kernel
theorem neg98 : (rows98.map (finiteEnergyTerm 23 X false)).sum = (103471619830022998794240 : ℤ) := by decide +kernel
theorem trg98 : rows98.all targetCheck = true := by decide +kernel

def rows99 : List (List ℕ) := [[10,5,5,3],[10,6,1,1,1,1,1,1,1],[10,6,2,1,1,1,1,1],[10,6,2,2,1,1,1],[10,6,2,2,2,1],[10,6,3,1,1,1,1],[10,6,3,2,1,1],[10,6,3,2,2],[10,6,3,3,1],[10,6,4,1,1,1],[10,6,4,2,1],[10,6,4,3],[10,6,5,1,1],[10,6,5,2],[10,6,6,1],[10,7,1,1,1,1,1,1]]
theorem src99 : rows99.all sourceCheck = true := by decide +kernel
theorem norm99 : (rows99.map (sourceTerm 23 X)).sum = (861733891296165888000 : ℤ) := by decide +kernel
theorem pos99 : (rows99.map (finiteEnergyTerm 23 X true)).sum = (269481422486136996495360 : ℤ) := by decide +kernel
theorem neg99 : (rows99.map (finiteEnergyTerm 23 X false)).sum = (186754968921705071247360 : ℤ) := by decide +kernel
theorem trg99 : rows99.all targetCheck = true := by decide +kernel

def rows100 : List (List ℕ) := [[10,7,2,1,1,1,1],[10,7,2,2,1,1],[10,7,2,2,2],[10,7,3,1,1,1],[10,7,3,2,1],[10,7,3,3],[10,7,4,1,1],[10,7,4,2],[10,7,5,1],[10,7,6],[10,8,1,1,1,1,1],[10,8,2,1,1,1],[10,8,2,2,1],[10,8,3,1,1],[10,8,3,2],[10,8,4,1]]
theorem src100 : rows100.all sourceCheck = true := by decide +kernel
theorem norm100 : (rows100.map (sourceTerm 23 X)).sum = (387780251083274649600 : ℤ) := by decide +kernel
theorem pos100 : (rows100.map (finiteEnergyTerm 23 X true)).sum = (40070625945271713792000 : ℤ) := by decide +kernel
theorem neg100 : (rows100.map (finiteEnergyTerm 23 X false)).sum = (30763899919273122201600 : ℤ) := by decide +kernel
theorem trg100 : rows100.all targetCheck = true := by decide +kernel

def rows101 : List (List ℕ) := [[10,8,5],[10,9,1,1,1,1],[10,9,2,1,1],[10,9,2,2],[10,9,3,1],[10,9,4],[10,10,1,1,1],[10,10,2,1],[10,10,3],[11,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1,1,1,1],[11,2,2,2,1,1,1,1,1,1],[11,2,2,2,2,1,1,1,1],[11,2,2,2,2,2,1,1],[11,2,2,2,2,2,2]]
theorem src101 : rows101.all sourceCheck = true := by decide +kernel
theorem norm101 : (rows101.map (sourceTerm 23 X)).sum = (775560502166549299200 : ℤ) := by decide +kernel
theorem pos101 : (rows101.map (finiteEnergyTerm 23 X true)).sum = (20423093223719131545600 : ℤ) := by decide +kernel
theorem neg101 : (rows101.map (finiteEnergyTerm 23 X false)).sum = (26627577241051525939200 : ℤ) := by decide +kernel
theorem trg101 : rows101.all targetCheck = true := by decide +kernel

def rows102 : List (List ℕ) := [[11,3,1,1,1,1,1,1,1,1,1],[11,3,2,1,1,1,1,1,1,1],[11,3,2,2,1,1,1,1,1],[11,3,2,2,2,1,1,1],[11,3,2,2,2,2,1],[11,3,3,1,1,1,1,1,1],[11,3,3,2,1,1,1,1],[11,3,3,2,2,1,1],[11,3,3,2,2,2],[11,3,3,3,1,1,1],[11,3,3,3,2,1],[11,3,3,3,3],[11,4,1,1,1,1,1,1,1,1],[11,4,2,1,1,1,1,1,1],[11,4,2,2,1,1,1,1],[11,4,2,2,2,1,1]]
theorem src102 : rows102.all sourceCheck = true := by decide +kernel
theorem norm102 : (rows102.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos102 : (rows102.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg102 : (rows102.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg102 : rows102.all targetCheck = true := by decide +kernel

def rows103 : List (List ℕ) := [[11,4,2,2,2,2],[11,4,3,1,1,1,1,1],[11,4,3,2,1,1,1],[11,4,3,2,2,1],[11,4,3,3,1,1],[11,4,3,3,2],[11,4,4,1,1,1,1],[11,4,4,2,1,1],[11,4,4,2,2],[11,4,4,3,1],[11,4,4,4],[11,5,1,1,1,1,1,1,1],[11,5,2,1,1,1,1,1],[11,5,2,2,1,1,1],[11,5,2,2,2,1],[11,5,3,1,1,1,1]]
theorem src103 : rows103.all sourceCheck = true := by decide +kernel
theorem norm103 : (rows103.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos103 : (rows103.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg103 : (rows103.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg103 : rows103.all targetCheck = true := by decide +kernel

def rows104 : List (List ℕ) := [[11,5,3,2,1,1],[11,5,3,2,2],[11,5,3,3,1],[11,5,4,1,1,1],[11,5,4,2,1],[11,5,4,3],[11,5,5,1,1],[11,5,5,2],[11,6,1,1,1,1,1,1],[11,6,2,1,1,1,1],[11,6,2,2,1,1],[11,6,2,2,2],[11,6,3,1,1,1],[11,6,3,2,1],[11,6,3,3],[11,6,4,1,1]]
theorem src104 : rows104.all sourceCheck = true := by decide +kernel
theorem norm104 : (rows104.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos104 : (rows104.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg104 : (rows104.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg104 : rows104.all targetCheck = true := by decide +kernel

def rows105 : List (List ℕ) := [[11,6,4,2],[11,6,5,1],[11,6,6],[11,7,1,1,1,1,1],[11,7,2,1,1,1],[11,7,2,2,1],[11,7,3,1,1],[11,7,3,2],[11,7,4,1],[11,7,5],[11,8,1,1,1,1],[11,8,2,1,1],[11,8,2,2],[11,8,3,1],[11,8,4],[11,9,1,1,1]]
theorem src105 : rows105.all sourceCheck = true := by decide +kernel
theorem norm105 : (rows105.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos105 : (rows105.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg105 : (rows105.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg105 : rows105.all targetCheck = true := by decide +kernel

def rows106 : List (List ℕ) := [[11,9,2,1],[11,9,3],[11,10,1,1],[11,10,2],[11,11,1],[12,1,1,1,1,1,1,1,1,1,1,1],[12,2,1,1,1,1,1,1,1,1,1],[12,2,2,1,1,1,1,1,1,1],[12,2,2,2,1,1,1,1,1],[12,2,2,2,2,1,1,1],[12,2,2,2,2,2,1],[12,3,1,1,1,1,1,1,1,1],[12,3,2,1,1,1,1,1,1],[12,3,2,2,1,1,1,1],[12,3,2,2,2,1,1],[12,3,2,2,2,2]]
theorem src106 : rows106.all sourceCheck = true := by decide +kernel
theorem norm106 : (rows106.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos106 : (rows106.map (finiteEnergyTerm 23 X true)).sum = (11316886518983077070438400 : ℤ) := by decide +kernel
theorem neg106 : (rows106.map (finiteEnergyTerm 23 X false)).sum = (11316886518983077070438400 : ℤ) := by decide +kernel
theorem trg106 : rows106.all targetCheck = true := by decide +kernel

def rows107 : List (List ℕ) := [[12,3,3,1,1,1,1,1],[12,3,3,2,1,1,1],[12,3,3,2,2,1],[12,3,3,3,1,1],[12,3,3,3,2],[12,4,1,1,1,1,1,1,1],[12,4,2,1,1,1,1,1],[12,4,2,2,1,1,1],[12,4,2,2,2,1],[12,4,3,1,1,1,1],[12,4,3,2,1,1],[12,4,3,2,2],[12,4,3,3,1],[12,4,4,1,1,1],[12,4,4,2,1],[12,4,4,3]]
theorem src107 : rows107.all sourceCheck = true := by decide +kernel
theorem norm107 : (rows107.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos107 : (rows107.map (finiteEnergyTerm 23 X true)).sum = (54135354099641278464000 : ℤ) := by decide +kernel
theorem neg107 : (rows107.map (finiteEnergyTerm 23 X false)).sum = (54135354099641278464000 : ℤ) := by decide +kernel
theorem trg107 : rows107.all targetCheck = true := by decide +kernel

def rows108 : List (List ℕ) := [[12,5,1,1,1,1,1,1],[12,5,2,1,1,1,1],[12,5,2,2,1,1],[12,5,2,2,2],[12,5,3,1,1,1],[12,5,3,2,1],[12,5,3,3],[12,5,4,1,1],[12,5,4,2],[12,5,5,1],[12,6,1,1,1,1,1],[12,6,2,1,1,1],[12,6,2,2,1],[12,6,3,1,1],[12,6,3,2],[12,6,4,1]]
theorem src108 : rows108.all sourceCheck = true := by decide +kernel
theorem norm108 : (rows108.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos108 : (rows108.map (finiteEnergyTerm 23 X true)).sum = (61355453060287011225600 : ℤ) := by decide +kernel
theorem neg108 : (rows108.map (finiteEnergyTerm 23 X false)).sum = (61355453060287011225600 : ℤ) := by decide +kernel
theorem trg108 : rows108.all targetCheck = true := by decide +kernel

def rows109 : List (List ℕ) := [[12,6,5],[12,7,1,1,1,1],[12,7,2,1,1],[12,7,2,2],[12,7,3,1],[12,7,4],[12,8,1,1,1],[12,8,2,1],[12,8,3],[12,9,1,1],[12,9,2],[12,10,1],[12,11],[13,1,1,1,1,1,1,1,1,1,1],[13,2,1,1,1,1,1,1,1,1],[13,2,2,1,1,1,1,1,1]]
theorem src109 : rows109.all sourceCheck = true := by decide +kernel
theorem norm109 : (rows109.map (sourceTerm 23 X)).sum = (323229122596071014400 : ℤ) := by decide +kernel
theorem pos109 : (rows109.map (finiteEnergyTerm 23 X true)).sum = (191383342914470538372710400 : ℤ) := by decide +kernel
theorem neg109 : (rows109.map (finiteEnergyTerm 23 X false)).sum = (190390383049855408216473600 : ℤ) := by decide +kernel
theorem trg109 : rows109.all targetCheck = true := by decide +kernel

def rows110 : List (List ℕ) := [[13,2,2,2,1,1,1,1],[13,2,2,2,2,1,1],[13,2,2,2,2,2],[13,3,1,1,1,1,1,1,1],[13,3,2,1,1,1,1,1],[13,3,2,2,1,1,1],[13,3,2,2,2,1],[13,3,3,1,1,1,1],[13,3,3,2,1,1],[13,3,3,2,2],[13,3,3,3,1],[13,4,1,1,1,1,1,1],[13,4,2,1,1,1,1],[13,4,2,2,1,1],[13,4,2,2,2],[13,4,3,1,1,1]]
theorem src110 : rows110.all sourceCheck = true := by decide +kernel
theorem norm110 : (rows110.map (sourceTerm 23 X)).sum = (744942118483132416000 : ℤ) := by decide +kernel
theorem pos110 : (rows110.map (finiteEnergyTerm 23 X true)).sum = (3601315349637091688448000 : ℤ) := by decide +kernel
theorem neg110 : (rows110.map (finiteEnergyTerm 23 X false)).sum = (3670102547289568051200000 : ℤ) := by decide +kernel
theorem trg110 : rows110.all targetCheck = true := by decide +kernel

def rows111 : List (List ℕ) := [[13,4,3,2,1],[13,4,3,3],[13,4,4,1,1],[13,4,4,2],[13,5,1,1,1,1,1],[13,5,2,1,1,1],[13,5,2,2,1],[13,5,3,1,1],[13,5,3,2],[13,5,4,1],[13,5,5],[13,6,1,1,1,1],[13,6,2,1,1],[13,6,2,2],[13,6,3,1],[13,6,4]]
theorem src111 : rows111.all sourceCheck = true := by decide +kernel
theorem norm111 : (rows111.map (sourceTerm 23 X)).sum = (636357335111014809600 : ℤ) := by decide +kernel
theorem pos111 : (rows111.map (finiteEnergyTerm 23 X true)).sum = (29272437415106681241600 : ℤ) := by decide +kernel
theorem neg111 : (rows111.map (finiteEnergyTerm 23 X false)).sum = (21636149393774503526400 : ℤ) := by decide +kernel
theorem trg111 : rows111.all targetCheck = true := by decide +kernel

def rows112 : List (List ℕ) := [[13,7,1,1,1],[13,7,2,1],[13,7,3],[13,8,1,1],[13,8,2],[13,9,1],[13,10],[14,1,1,1,1,1,1,1,1,1],[14,2,1,1,1,1,1,1,1],[14,2,2,1,1,1,1,1],[14,2,2,2,1,1,1],[14,2,2,2,2,1],[14,3,1,1,1,1,1,1],[14,3,2,1,1,1,1],[14,3,2,2,1,1],[14,3,2,2,2]]
theorem src112 : rows112.all sourceCheck = true := by decide +kernel
theorem norm112 : (rows112.map (sourceTerm 23 X)).sum = (284088096031703040000 : ℤ) := by decide +kernel
theorem pos112 : (rows112.map (finiteEnergyTerm 23 X true)).sum = (1931799053015580672000 : ℤ) := by decide +kernel
theorem neg112 : (rows112.map (finiteEnergyTerm 23 X false)).sum = (3068151437142392832000 : ℤ) := by decide +kernel
theorem trg112 : rows112.all targetCheck = true := by decide +kernel

def rows113 : List (List ℕ) := [[14,3,3,1,1,1],[14,3,3,2,1],[14,3,3,3],[14,4,1,1,1,1,1],[14,4,2,1,1,1],[14,4,2,2,1],[14,4,3,1,1],[14,4,3,2],[14,4,4,1],[14,5,1,1,1,1],[14,5,2,1,1],[14,5,2,2],[14,5,3,1],[14,5,4],[14,6,1,1,1],[14,6,2,1]]
theorem src113 : rows113.all sourceCheck = true := by decide +kernel
theorem norm113 : (rows113.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos113 : (rows113.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg113 : (rows113.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg113 : rows113.all targetCheck = true := by decide +kernel

def rows114 : List (List ℕ) := [[14,6,3],[14,7,1,1],[14,7,2],[14,8,1],[14,9],[15,1,1,1,1,1,1,1,1],[15,2,1,1,1,1,1,1],[15,2,2,1,1,1,1],[15,2,2,2,1,1],[15,2,2,2,2],[15,3,1,1,1,1,1],[15,3,2,1,1,1],[15,3,2,2,1],[15,3,3,1,1],[15,3,3,2],[15,4,1,1,1,1]]
theorem src114 : rows114.all sourceCheck = true := by decide +kernel
theorem norm114 : (rows114.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos114 : (rows114.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg114 : (rows114.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg114 : rows114.all targetCheck = true := by decide +kernel

def rows115 : List (List ℕ) := [[15,4,2,1,1],[15,4,2,2],[15,4,3,1],[15,4,4],[15,5,1,1,1],[15,5,2,1],[15,5,3],[15,6,1,1],[15,6,2],[15,7,1],[15,8],[16,1,1,1,1,1,1,1],[16,2,1,1,1,1,1],[16,2,2,1,1,1],[16,2,2,2,1],[16,3,1,1,1,1]]
theorem src115 : rows115.all sourceCheck = true := by decide +kernel
theorem norm115 : (rows115.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos115 : (rows115.map (finiteEnergyTerm 23 X true)).sum = (119360402681320120320000 : ℤ) := by decide +kernel
theorem neg115 : (rows115.map (finiteEnergyTerm 23 X false)).sum = (119360402681320120320000 : ℤ) := by decide +kernel
theorem trg115 : rows115.all targetCheck = true := by decide +kernel

def rows116 : List (List ℕ) := [[16,3,2,1,1],[16,3,2,2],[16,3,3,1],[16,4,1,1,1],[16,4,2,1],[16,4,3],[16,5,1,1],[16,5,2],[16,6,1],[16,7],[17,1,1,1,1,1,1],[17,2,1,1,1,1],[17,2,2,1,1],[17,2,2,2],[17,3,1,1,1],[17,3,2,1]]
theorem src116 : rows116.all sourceCheck = true := by decide +kernel
theorem norm116 : (rows116.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos116 : (rows116.map (finiteEnergyTerm 23 X true)).sum = (29288693567268495360000 : ℤ) := by decide +kernel
theorem neg116 : (rows116.map (finiteEnergyTerm 23 X false)).sum = (29288693567268495360000 : ℤ) := by decide +kernel
theorem trg116 : rows116.all targetCheck = true := by decide +kernel

def rows117 : List (List ℕ) := [[17,3,3],[17,4,1,1],[17,4,2],[17,5,1],[17,6],[18,1,1,1,1,1],[18,2,1,1,1],[18,2,2,1],[18,3,1,1],[18,3,2],[18,4,1],[18,5],[19,1,1,1,1],[19,2,1,1],[19,2,2],[19,3,1]]
theorem src117 : rows117.all sourceCheck = true := by decide +kernel
theorem norm117 : (rows117.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos117 : (rows117.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg117 : (rows117.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg117 : rows117.all targetCheck = true := by decide +kernel

def rows118 : List (List ℕ) := [[19,4],[20,1,1,1],[20,2,1],[20,3],[21,1,1],[21,2],[22,1],[23]]
theorem src118 : rows118.all sourceCheck = true := by decide +kernel
theorem norm118 : (rows118.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos118 : (rows118.map (finiteEnergyTerm 23 X true)).sum = (15511210043330985984000 : ℤ) := by decide +kernel
theorem neg118 : (rows118.map (finiteEnergyTerm 23 X false)).sum = (15511210043330985984000 : ℤ) := by decide +kernel
theorem trg118 : rows118.all targetCheck = true := by decide +kernel


#print axioms trg118
end
end KiwiLean.S0047.FiniteAtlas23
