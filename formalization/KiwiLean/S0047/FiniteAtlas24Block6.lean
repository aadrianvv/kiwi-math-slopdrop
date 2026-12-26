import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows90 : List (List ℕ) := [[8,8,3,2,2,1],[8,8,3,3,1,1],[8,8,3,3,2],[8,8,4,1,1,1,1],[8,8,4,2,1,1],[8,8,4,2,2],[8,8,4,3,1],[8,8,4,4],[8,8,5,1,1,1],[8,8,5,2,1],[8,8,5,3],[8,8,6,1,1],[8,8,6,2],[8,8,7,1],[8,8,8],[9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src90 : rows90.all sourceCheck = true := by decide +kernel
theorem norm90 : (rows90.map (sourceTerm 24 X)).sum = (10040738644120504320000 : ℤ) := by decide +kernel
theorem pos90 : (rows90.map (finiteEnergyTerm 24 X true)).sum = (14827678104323306686464000 : ℤ) := by decide +kernel
theorem neg90 : (rows90.map (finiteEnergyTerm 24 X false)).sum = (13946862962577011410944000 : ℤ) := by decide +kernel
theorem trg90 : rows90.all targetCheck = true := by decide +kernel

def rows91 : List (List ℕ) := [[9,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,1,1,1,1,1,1,1],[9,2,2,2,2,2,1,1,1,1,1],[9,2,2,2,2,2,2,1,1,1],[9,2,2,2,2,2,2,2,1],[9,3,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1,1,1],[9,3,2,2,2,1,1,1,1,1,1],[9,3,2,2,2,2,1,1,1,1],[9,3,2,2,2,2,2,1,1],[9,3,2,2,2,2,2,2],[9,3,3,1,1,1,1,1,1,1,1,1],[9,3,3,2,1,1,1,1,1,1,1]]
theorem src91 : rows91.all sourceCheck = true := by decide +kernel
theorem norm91 : (rows91.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos91 : (rows91.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg91 : (rows91.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg91 : rows91.all targetCheck = true := by decide +kernel

def rows92 : List (List ℕ) := [[9,3,3,2,2,1,1,1,1,1],[9,3,3,2,2,2,1,1,1],[9,3,3,2,2,2,2,1],[9,3,3,3,1,1,1,1,1,1],[9,3,3,3,2,1,1,1,1],[9,3,3,3,2,2,1,1],[9,3,3,3,2,2,2],[9,3,3,3,3,1,1,1],[9,3,3,3,3,2,1],[9,3,3,3,3,3],[9,4,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1,1,1],[9,4,2,2,1,1,1,1,1,1,1],[9,4,2,2,2,1,1,1,1,1],[9,4,2,2,2,2,1,1,1],[9,4,2,2,2,2,2,1]]
theorem src92 : rows92.all sourceCheck = true := by decide +kernel
theorem norm92 : (rows92.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos92 : (rows92.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg92 : (rows92.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg92 : rows92.all targetCheck = true := by decide +kernel

def rows93 : List (List ℕ) := [[9,4,3,1,1,1,1,1,1,1,1],[9,4,3,2,1,1,1,1,1,1],[9,4,3,2,2,1,1,1,1],[9,4,3,2,2,2,1,1],[9,4,3,2,2,2,2],[9,4,3,3,1,1,1,1,1],[9,4,3,3,2,1,1,1],[9,4,3,3,2,2,1],[9,4,3,3,3,1,1],[9,4,3,3,3,2],[9,4,4,1,1,1,1,1,1,1],[9,4,4,2,1,1,1,1,1],[9,4,4,2,2,1,1,1],[9,4,4,2,2,2,1],[9,4,4,3,1,1,1,1],[9,4,4,3,2,1,1]]
theorem src93 : rows93.all sourceCheck = true := by decide +kernel
theorem norm93 : (rows93.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos93 : (rows93.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg93 : (rows93.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg93 : rows93.all targetCheck = true := by decide +kernel

def rows94 : List (List ℕ) := [[9,4,4,3,2,2],[9,4,4,3,3,1],[9,4,4,4,1,1,1],[9,4,4,4,2,1],[9,4,4,4,3],[9,5,1,1,1,1,1,1,1,1,1,1],[9,5,2,1,1,1,1,1,1,1,1],[9,5,2,2,1,1,1,1,1,1],[9,5,2,2,2,1,1,1,1],[9,5,2,2,2,2,1,1],[9,5,2,2,2,2,2],[9,5,3,1,1,1,1,1,1,1],[9,5,3,2,1,1,1,1,1],[9,5,3,2,2,1,1,1],[9,5,3,2,2,2,1],[9,5,3,3,1,1,1,1]]
theorem src94 : rows94.all sourceCheck = true := by decide +kernel
theorem norm94 : (rows94.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos94 : (rows94.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg94 : (rows94.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg94 : rows94.all targetCheck = true := by decide +kernel

def rows95 : List (List ℕ) := [[9,5,3,3,2,1,1],[9,5,3,3,2,2],[9,5,3,3,3,1],[9,5,4,1,1,1,1,1,1],[9,5,4,2,1,1,1,1],[9,5,4,2,2,1,1],[9,5,4,2,2,2],[9,5,4,3,1,1,1],[9,5,4,3,2,1],[9,5,4,3,3],[9,5,4,4,1,1],[9,5,4,4,2],[9,5,5,1,1,1,1,1],[9,5,5,2,1,1,1],[9,5,5,2,2,1],[9,5,5,3,1,1]]
theorem src95 : rows95.all sourceCheck = true := by decide +kernel
theorem norm95 : (rows95.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos95 : (rows95.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg95 : (rows95.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg95 : rows95.all targetCheck = true := by decide +kernel

def rows96 : List (List ℕ) := [[9,5,5,3,2],[9,5,5,4,1],[9,5,5,5],[9,6,1,1,1,1,1,1,1,1,1],[9,6,2,1,1,1,1,1,1,1],[9,6,2,2,1,1,1,1,1],[9,6,2,2,2,1,1,1],[9,6,2,2,2,2,1],[9,6,3,1,1,1,1,1,1],[9,6,3,2,1,1,1,1],[9,6,3,2,2,1,1],[9,6,3,2,2,2],[9,6,3,3,1,1,1],[9,6,3,3,2,1],[9,6,3,3,3],[9,6,4,1,1,1,1,1]]
theorem src96 : rows96.all sourceCheck = true := by decide +kernel
theorem norm96 : (rows96.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos96 : (rows96.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg96 : (rows96.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg96 : rows96.all targetCheck = true := by decide +kernel

def rows97 : List (List ℕ) := [[9,6,4,2,1,1,1],[9,6,4,2,2,1],[9,6,4,3,1,1],[9,6,4,3,2],[9,6,4,4,1],[9,6,5,1,1,1,1],[9,6,5,2,1,1],[9,6,5,2,2],[9,6,5,3,1],[9,6,5,4],[9,6,6,1,1,1],[9,6,6,2,1],[9,6,6,3],[9,7,1,1,1,1,1,1,1,1],[9,7,2,1,1,1,1,1,1],[9,7,2,2,1,1,1,1]]
theorem src97 : rows97.all sourceCheck = true := by decide +kernel
theorem norm97 : (rows97.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos97 : (rows97.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg97 : (rows97.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg97 : rows97.all targetCheck = true := by decide +kernel

def rows98 : List (List ℕ) := [[9,7,2,2,2,1,1],[9,7,2,2,2,2],[9,7,3,1,1,1,1,1],[9,7,3,2,1,1,1],[9,7,3,2,2,1],[9,7,3,3,1,1],[9,7,3,3,2],[9,7,4,1,1,1,1],[9,7,4,2,1,1],[9,7,4,2,2],[9,7,4,3,1],[9,7,4,4],[9,7,5,1,1,1],[9,7,5,2,1],[9,7,5,3],[9,7,6,1,1]]
theorem src98 : rows98.all sourceCheck = true := by decide +kernel
theorem norm98 : (rows98.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos98 : (rows98.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg98 : (rows98.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg98 : rows98.all targetCheck = true := by decide +kernel

def rows99 : List (List ℕ) := [[9,7,6,2],[9,7,7,1],[9,8,1,1,1,1,1,1,1],[9,8,2,1,1,1,1,1],[9,8,2,2,1,1,1],[9,8,2,2,2,1],[9,8,3,1,1,1,1],[9,8,3,2,1,1],[9,8,3,2,2],[9,8,3,3,1],[9,8,4,1,1,1],[9,8,4,2,1],[9,8,4,3],[9,8,5,1,1],[9,8,5,2],[9,8,6,1]]
theorem src99 : rows99.all sourceCheck = true := by decide +kernel
theorem norm99 : (rows99.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos99 : (rows99.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg99 : (rows99.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg99 : rows99.all targetCheck = true := by decide +kernel

def rows100 : List (List ℕ) := [[9,8,7],[9,9,1,1,1,1,1,1],[9,9,2,1,1,1,1],[9,9,2,2,1,1],[9,9,2,2,2],[9,9,3,1,1,1],[9,9,3,2,1],[9,9,3,3],[9,9,4,1,1],[9,9,4,2],[9,9,5,1],[9,9,6],[10,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,2,1,1,1,1,1,1,1,1,1,1],[10,2,2,2,1,1,1,1,1,1,1,1]]
theorem src100 : rows100.all sourceCheck = true := by decide +kernel
theorem norm100 : (rows100.map (sourceTerm 24 X)).sum = (5650512230070573465600 : ℤ) := by decide +kernel
theorem pos100 : (rows100.map (finiteEnergyTerm 24 X true)).sum = (407543230573851123707332608000 : ℤ) := by decide +kernel
theorem neg100 : (rows100.map (finiteEnergyTerm 24 X false)).sum = (409194581472064788661507276800 : ℤ) := by decide +kernel
theorem trg100 : rows100.all targetCheck = true := by decide +kernel

def rows101 : List (List ℕ) := [[10,2,2,2,2,1,1,1,1,1,1],[10,2,2,2,2,2,1,1,1,1],[10,2,2,2,2,2,2,1,1],[10,2,2,2,2,2,2,2],[10,3,1,1,1,1,1,1,1,1,1,1,1],[10,3,2,1,1,1,1,1,1,1,1,1],[10,3,2,2,1,1,1,1,1,1,1],[10,3,2,2,2,1,1,1,1,1],[10,3,2,2,2,2,1,1,1],[10,3,2,2,2,2,2,1],[10,3,3,1,1,1,1,1,1,1,1],[10,3,3,2,1,1,1,1,1,1],[10,3,3,2,2,1,1,1,1],[10,3,3,2,2,2,1,1],[10,3,3,2,2,2,2],[10,3,3,3,1,1,1,1,1]]
theorem src101 : rows101.all sourceCheck = true := by decide +kernel
theorem norm101 : (rows101.map (sourceTerm 24 X)).sum = (18696547820086456320000 : ℤ) := by decide +kernel
theorem pos101 : (rows101.map (finiteEnergyTerm 24 X true)).sum = (8030202662595608593015357440 : ℤ) := by decide +kernel
theorem neg101 : (rows101.map (finiteEnergyTerm 24 X false)).sum = (11153435548636015803690762240 : ℤ) := by decide +kernel
theorem trg101 : rows101.all targetCheck = true := by decide +kernel

def rows102 : List (List ℕ) := [[10,3,3,3,2,1,1,1],[10,3,3,3,2,2,1],[10,3,3,3,3,1,1],[10,3,3,3,3,2],[10,4,1,1,1,1,1,1,1,1,1,1],[10,4,2,1,1,1,1,1,1,1,1],[10,4,2,2,1,1,1,1,1,1],[10,4,2,2,2,1,1,1,1],[10,4,2,2,2,2,1,1],[10,4,2,2,2,2,2],[10,4,3,1,1,1,1,1,1,1],[10,4,3,2,1,1,1,1,1],[10,4,3,2,2,1,1,1],[10,4,3,2,2,2,1],[10,4,3,3,1,1,1,1],[10,4,3,3,2,1,1]]
theorem src102 : rows102.all sourceCheck = true := by decide +kernel
theorem norm102 : (rows102.map (sourceTerm 24 X)).sum = (13046035590015882854400 : ℤ) := by decide +kernel
theorem pos102 : (rows102.map (finiteEnergyTerm 24 X true)).sum = (64255929926693540278763520 : ℤ) := by decide +kernel
theorem neg102 : (rows102.map (finiteEnergyTerm 24 X false)).sum = (53337145999763049787883520 : ℤ) := by decide +kernel
theorem trg102 : rows102.all targetCheck = true := by decide +kernel

def rows103 : List (List ℕ) := [[10,4,3,3,2,2],[10,4,3,3,3,1],[10,4,4,1,1,1,1,1,1],[10,4,4,2,1,1,1,1],[10,4,4,2,2,1,1],[10,4,4,2,2,2],[10,4,4,3,1,1,1],[10,4,4,3,2,1],[10,4,4,3,3],[10,4,4,4,1,1],[10,4,4,4,2],[10,5,1,1,1,1,1,1,1,1,1],[10,5,2,1,1,1,1,1,1,1],[10,5,2,2,1,1,1,1,1],[10,5,2,2,2,1,1,1],[10,5,2,2,2,2,1]]
theorem src103 : rows103.all sourceCheck = true := by decide +kernel
theorem norm103 : (rows103.map (sourceTerm 24 X)).sum = (16231373366771353190400 : ℤ) := by decide +kernel
theorem pos103 : (rows103.map (finiteEnergyTerm 24 X true)).sum = (11797493975885190846873600 : ℤ) := by decide +kernel
theorem neg103 : (rows103.map (finiteEnergyTerm 24 X false)).sum = (16079917480133971348684800 : ℤ) := by decide +kernel
theorem trg103 : rows103.all targetCheck = true := by decide +kernel

def rows104 : List (List ℕ) := [[10,5,3,1,1,1,1,1,1],[10,5,3,2,1,1,1,1],[10,5,3,2,2,1,1],[10,5,3,2,2,2],[10,5,3,3,1,1,1],[10,5,3,3,2,1],[10,5,3,3,3],[10,5,4,1,1,1,1,1],[10,5,4,2,1,1,1],[10,5,4,2,2,1],[10,5,4,3,1,1],[10,5,4,3,2],[10,5,4,4,1],[10,5,5,1,1,1,1],[10,5,5,2,1,1],[10,5,5,2,2]]
theorem src104 : rows104.all sourceCheck = true := by decide +kernel
theorem norm104 : (rows104.map (sourceTerm 24 X)).sum = (12408968034664788787200 : ℤ) := by decide +kernel
theorem pos104 : (rows104.map (finiteEnergyTerm 24 X true)).sum = (2150163936206541277102080 : ℤ) := by decide +kernel
theorem neg104 : (rows104.map (finiteEnergyTerm 24 X false)).sum = (4234870566030225793351680 : ℤ) := by decide +kernel
theorem trg104 : rows104.all targetCheck = true := by decide +kernel

def rows105 : List (List ℕ) := [[10,5,5,3,1],[10,5,5,4],[10,6,1,1,1,1,1,1,1,1],[10,6,2,1,1,1,1,1,1],[10,6,2,2,1,1,1,1],[10,6,2,2,2,1,1],[10,6,2,2,2,2],[10,6,3,1,1,1,1,1],[10,6,3,2,1,1,1],[10,6,3,2,2,1],[10,6,3,3,1,1],[10,6,3,3,2],[10,6,4,1,1,1,1],[10,6,4,2,1,1],[10,6,4,2,2],[10,6,4,3,1]]
theorem src105 : rows105.all sourceCheck = true := by decide +kernel
theorem norm105 : (rows105.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos105 : (rows105.map (finiteEnergyTerm 24 X true)).sum = (59563046566390986178560 : ℤ) := by decide +kernel
theorem neg105 : (rows105.map (finiteEnergyTerm 24 X false)).sum = (59563046566390986178560 : ℤ) := by decide +kernel
theorem trg105 : rows105.all targetCheck = true := by decide +kernel

def rows106 : List (List ℕ) := [[10,6,4,4],[10,6,5,1,1,1],[10,6,5,2,1],[10,6,5,3],[10,6,6,1,1],[10,6,6,2],[10,7,1,1,1,1,1,1,1],[10,7,2,1,1,1,1,1],[10,7,2,2,1,1,1],[10,7,2,2,2,1],[10,7,3,1,1,1,1],[10,7,3,2,1,1],[10,7,3,2,2],[10,7,3,3,1],[10,7,4,1,1,1],[10,7,4,2,1]]
theorem src106 : rows106.all sourceCheck = true := by decide +kernel
theorem norm106 : (rows106.map (sourceTerm 24 X)).sum = (11227161555172904140800 : ℤ) := by decide +kernel
theorem pos106 : (rows106.map (finiteEnergyTerm 24 X true)).sum = (458962987785526915891200 : ℤ) := by decide +kernel
theorem neg106 : (rows106.map (finiteEnergyTerm 24 X false)).sum = (614961443078455689216000 : ℤ) := by decide +kernel
theorem trg106 : rows106.all targetCheck = true := by decide +kernel

def rows107 : List (List ℕ) := [[10,7,4,3],[10,7,5,1,1],[10,7,5,2],[10,7,6,1],[10,7,7],[10,8,1,1,1,1,1,1],[10,8,2,1,1,1,1],[10,8,2,2,1,1],[10,8,2,2,2],[10,8,3,1,1,1],[10,8,3,2,1],[10,8,3,3],[10,8,4,1,1],[10,8,4,2],[10,8,5,1],[10,8,6]]
theorem src107 : rows107.all sourceCheck = true := by decide +kernel
theorem norm107 : (rows107.map (sourceTerm 24 X)).sum = (22011145680536351539200 : ℤ) := by decide +kernel
theorem pos107 : (rows107.map (finiteEnergyTerm 24 X true)).sum = (6067774332079743880396800 : ℤ) := by decide +kernel
theorem neg107 : (rows107.map (finiteEnergyTerm 24 X false)).sum = (4298610032280392564736000 : ℤ) := by decide +kernel
theorem trg107 : rows107.all targetCheck = true := by decide +kernel

def rows108 : List (List ℕ) := [[10,9,1,1,1,1,1],[10,9,2,1,1,1],[10,9,2,2,1],[10,9,3,1,1],[10,9,3,2],[10,9,4,1],[10,9,5],[10,10,1,1,1,1],[10,10,2,1,1],[10,10,2,2],[10,10,3,1],[10,10,4],[11,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1,1,1,1,1],[11,2,2,2,1,1,1,1,1,1,1]]
theorem src108 : rows108.all sourceCheck = true := by decide +kernel
theorem norm108 : (rows108.map (sourceTerm 24 X)).sum = (12408968034664788787200 : ℤ) := by decide +kernel
theorem pos108 : (rows108.map (finiteEnergyTerm 24 X true)).sum = (335042136935949297254400 : ℤ) := by decide +kernel
theorem neg108 : (rows108.map (finiteEnergyTerm 24 X false)).sum = (632857369767904228147200 : ℤ) := by decide +kernel
theorem trg108 : rows108.all targetCheck = true := by decide +kernel

def rows109 : List (List ℕ) := [[11,2,2,2,2,1,1,1,1,1],[11,2,2,2,2,2,1,1,1],[11,2,2,2,2,2,2,1],[11,3,1,1,1,1,1,1,1,1,1,1],[11,3,2,1,1,1,1,1,1,1,1],[11,3,2,2,1,1,1,1,1,1],[11,3,2,2,2,1,1,1,1],[11,3,2,2,2,2,1,1],[11,3,2,2,2,2,2],[11,3,3,1,1,1,1,1,1,1],[11,3,3,2,1,1,1,1,1],[11,3,3,2,2,1,1,1],[11,3,3,2,2,2,1],[11,3,3,3,1,1,1,1],[11,3,3,3,2,1,1],[11,3,3,3,2,2]]
theorem src109 : rows109.all sourceCheck = true := by decide +kernel
theorem norm109 : (rows109.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos109 : (rows109.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg109 : (rows109.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg109 : rows109.all targetCheck = true := by decide +kernel

def rows110 : List (List ℕ) := [[11,3,3,3,3,1],[11,4,1,1,1,1,1,1,1,1,1],[11,4,2,1,1,1,1,1,1,1],[11,4,2,2,1,1,1,1,1],[11,4,2,2,2,1,1,1],[11,4,2,2,2,2,1],[11,4,3,1,1,1,1,1,1],[11,4,3,2,1,1,1,1],[11,4,3,2,2,1,1],[11,4,3,2,2,2],[11,4,3,3,1,1,1],[11,4,3,3,2,1],[11,4,3,3,3],[11,4,4,1,1,1,1,1],[11,4,4,2,1,1,1],[11,4,4,2,2,1]]
theorem src110 : rows110.all sourceCheck = true := by decide +kernel
theorem norm110 : (rows110.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos110 : (rows110.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg110 : (rows110.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg110 : rows110.all targetCheck = true := by decide +kernel

def rows111 : List (List ℕ) := [[11,4,4,3,1,1],[11,4,4,3,2],[11,4,4,4,1],[11,5,1,1,1,1,1,1,1,1],[11,5,2,1,1,1,1,1,1],[11,5,2,2,1,1,1,1],[11,5,2,2,2,1,1],[11,5,2,2,2,2],[11,5,3,1,1,1,1,1],[11,5,3,2,1,1,1],[11,5,3,2,2,1],[11,5,3,3,1,1],[11,5,3,3,2],[11,5,4,1,1,1,1],[11,5,4,2,1,1],[11,5,4,2,2]]
theorem src111 : rows111.all sourceCheck = true := by decide +kernel
theorem norm111 : (rows111.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos111 : (rows111.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg111 : (rows111.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg111 : rows111.all targetCheck = true := by decide +kernel


#print axioms trg111
end
end KiwiLean.S0047.FiniteAtlas24
