import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows90 : List (List ℕ) := [[10,4,2,2,2,2],[10,4,3,1,1,1,1,1],[10,4,3,2,1,1,1],[10,4,3,2,2,1],[10,4,3,3,1,1],[10,4,3,3,2],[10,4,4,1,1,1,1],[10,4,4,2,1,1],[10,4,4,2,2],[10,4,4,3,1],[10,4,4,4],[10,5,1,1,1,1,1,1,1],[10,5,2,1,1,1,1,1],[10,5,2,2,1,1,1],[10,5,2,2,2,1],[10,5,3,1,1,1,1]]
theorem src90 : rows90.all sourceCheck = true := by decide +kernel
theorem norm90 : (rows90.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos90 : (rows90.map (finiteEnergyTerm 22 X true)).sum = (9402578310284070912000 : ℤ) := by decide +kernel
theorem neg90 : (rows90.map (finiteEnergyTerm 22 X false)).sum = (9402578310284070912000 : ℤ) := by decide +kernel
theorem trg90 : rows90.all targetCheck = true := by decide +kernel

def rows91 : List (List ℕ) := [[10,5,3,2,1,1],[10,5,3,2,2],[10,5,3,3,1],[10,5,4,1,1,1],[10,5,4,2,1],[10,5,4,3],[10,5,5,1,1],[10,5,5,2],[10,6,1,1,1,1,1,1],[10,6,2,1,1,1,1],[10,6,2,2,1,1],[10,6,2,2,2],[10,6,3,1,1,1],[10,6,3,2,1],[10,6,3,3],[10,6,4,1,1]]
theorem src91 : rows91.all sourceCheck = true := by decide +kernel
theorem norm91 : (rows91.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos91 : (rows91.map (finiteEnergyTerm 22 X true)).sum = (7905471785369174016000 : ℤ) := by decide +kernel
theorem neg91 : (rows91.map (finiteEnergyTerm 22 X false)).sum = (7905471785369174016000 : ℤ) := by decide +kernel
theorem trg91 : rows91.all targetCheck = true := by decide +kernel

def rows92 : List (List ℕ) := [[10,6,4,2],[10,6,5,1],[10,6,6],[10,7,1,1,1,1,1],[10,7,2,1,1,1],[10,7,2,2,1],[10,7,3,1,1],[10,7,3,2],[10,7,4,1],[10,7,5],[10,8,1,1,1,1],[10,8,2,1,1],[10,8,2,2],[10,8,3,1],[10,8,4]]
theorem src92 : rows92.all sourceCheck = true := by decide +kernel
theorem norm92 : (rows92.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos92 : (rows92.map (finiteEnergyTerm 22 X true)).sum = (936667273148006400000 : ℤ) := by decide +kernel
theorem neg92 : (rows92.map (finiteEnergyTerm 22 X false)).sum = (936667273148006400000 : ℤ) := by decide +kernel
theorem trg92 : rows92.all targetCheck = true := by decide +kernel

def rows93 : List (List ℕ) := [[10,9,1,1,1],[10,9,2,1],[10,9,3],[10,10,1,1],[10,10,2],[11,1,1,1,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1,1,1],[11,2,2,2,1,1,1,1,1],[11,2,2,2,2,1,1,1],[11,2,2,2,2,2,1],[11,3,1,1,1,1,1,1,1,1],[11,3,2,1,1,1,1,1,1],[11,3,2,2,1,1,1,1],[11,3,2,2,2,1,1],[11,3,2,2,2,2]]
theorem src93 : rows93.all sourceCheck = true := by decide +kernel
theorem norm93 : (rows93.map (sourceTerm 22 X)).sum = (26786251110024806400 : ℤ) := by decide +kernel
theorem pos93 : (rows93.map (finiteEnergyTerm 22 X true)).sum = (5268252209314831530393600 : ℤ) := by decide +kernel
theorem neg93 : (rows93.map (finiteEnergyTerm 22 X false)).sum = (5311590757895526270566400 : ℤ) := by decide +kernel
theorem trg93 : rows93.all targetCheck = true := by decide +kernel

def rows94 : List (List ℕ) := [[11,3,3,1,1,1,1,1],[11,3,3,2,1,1,1],[11,3,3,2,2,1],[11,3,3,3,1,1],[11,3,3,3,2],[11,4,1,1,1,1,1,1,1],[11,4,2,1,1,1,1,1],[11,4,2,2,1,1,1],[11,4,2,2,2,1],[11,4,3,1,1,1,1],[11,4,3,2,1,1],[11,4,3,2,2],[11,4,3,3,1],[11,4,4,1,1,1],[11,4,4,2,1],[11,4,4,3]]
theorem src94 : rows94.all sourceCheck = true := by decide +kernel
theorem norm94 : (rows94.map (sourceTerm 22 X)).sum = (28100018194440192000 : ℤ) := by decide +kernel
theorem pos94 : (rows94.map (finiteEnergyTerm 22 X true)).sum = (1152830616574500864000 : ℤ) := by decide +kernel
theorem neg94 : (rows94.map (finiteEnergyTerm 22 X false)).sum = (1377630762130022400000 : ℤ) := by decide +kernel
theorem trg94 : rows94.all targetCheck = true := by decide +kernel

def rows95 : List (List ℕ) := [[11,5,1,1,1,1,1,1],[11,5,2,1,1,1,1],[11,5,2,2,1,1],[11,5,2,2,2],[11,5,3,1,1,1],[11,5,3,2,1],[11,5,3,3],[11,5,4,1,1],[11,5,4,2],[11,5,5,1],[11,6,1,1,1,1,1],[11,6,2,1,1,1],[11,6,2,2,1],[11,6,3,1,1],[11,6,3,2],[11,6,4,1]]
theorem src95 : rows95.all sourceCheck = true := by decide +kernel
theorem norm95 : (rows95.map (sourceTerm 22 X)).sum = (32698202989894041600 : ℤ) := by decide +kernel
theorem pos95 : (rows95.map (finiteEnergyTerm 22 X true)).sum = (3277994849736877670400 : ℤ) := by decide +kernel
theorem neg95 : (rows95.map (finiteEnergyTerm 22 X false)).sum = (4324337345413487001600 : ℤ) := by decide +kernel
theorem trg95 : rows95.all targetCheck = true := by decide +kernel

def rows96 : List (List ℕ) := [[11,6,5],[11,7,1,1,1,1],[11,7,2,1,1],[11,7,2,2],[11,7,3,1],[11,7,4],[11,8,1,1,1],[11,8,2,1],[11,8,3],[11,9,1,1]]
theorem src96 : rows96.all sourceCheck = true := by decide +kernel
theorem norm96 : (rows96.map (sourceTerm 22 X)).sum = (14597412049059840000 : ℤ) := by decide +kernel
theorem pos96 : (rows96.map (finiteEnergyTerm 22 X true)).sum = (270052122907607040000 : ℤ) := by decide +kernel
theorem neg96 : (rows96.map (finiteEnergyTerm 22 X false)).sum = (211662474711367680000 : ℤ) := by decide +kernel
theorem trg96 : rows96.all targetCheck = true := by decide +kernel

def rows97 : List (List ℕ) := [[11,9,2],[11,10,1],[11,11],[12,1,1,1,1,1,1,1,1,1,1],[12,2,1,1,1,1,1,1,1,1],[12,2,2,1,1,1,1,1,1],[12,2,2,2,1,1,1,1],[12,2,2,2,2,1,1],[12,2,2,2,2,2],[12,3,1,1,1,1,1,1,1],[12,3,2,1,1,1,1,1],[12,3,2,2,1,1,1],[12,3,2,2,2,1],[12,3,3,1,1,1,1],[12,3,3,2,1,1],[12,3,3,2,2]]
theorem src97 : rows97.all sourceCheck = true := by decide +kernel
theorem norm97 : (rows97.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos97 : (rows97.map (finiteEnergyTerm 22 X true)).sum = (591575931744754257100800 : ℤ) := by decide +kernel
theorem neg97 : (rows97.map (finiteEnergyTerm 22 X false)).sum = (591575931744754257100800 : ℤ) := by decide +kernel
theorem trg97 : rows97.all targetCheck = true := by decide +kernel

def rows98 : List (List ℕ) := [[12,3,3,3,1],[12,4,1,1,1,1,1,1],[12,4,2,1,1,1,1],[12,4,2,2,1,1],[12,4,2,2,2],[12,4,3,1,1,1],[12,4,3,2,1],[12,4,3,3],[12,4,4,1,1],[12,4,4,2],[12,5,1,1,1,1,1],[12,5,2,1,1,1],[12,5,2,2,1],[12,5,3,1,1],[12,5,3,2],[12,5,4,1]]
theorem src98 : rows98.all sourceCheck = true := by decide +kernel
theorem norm98 : (rows98.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos98 : (rows98.map (finiteEnergyTerm 22 X true)).sum = (1222246717316687462400 : ℤ) := by decide +kernel
theorem neg98 : (rows98.map (finiteEnergyTerm 22 X false)).sum = (1222246717316687462400 : ℤ) := by decide +kernel
theorem trg98 : rows98.all targetCheck = true := by decide +kernel

def rows99 : List (List ℕ) := [[12,5,5],[12,6,1,1,1,1],[12,6,2,1,1],[12,6,2,2],[12,6,3,1],[12,6,4],[12,7,1,1,1],[12,7,2,1],[12,7,3],[12,8,1,1],[12,8,2]]
theorem src99 : rows99.all sourceCheck = true := by decide +kernel
theorem norm99 : (rows99.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos99 : (rows99.map (finiteEnergyTerm 22 X true)).sum = (939878703798799564800 : ℤ) := by decide +kernel
theorem neg99 : (rows99.map (finiteEnergyTerm 22 X false)).sum = (939878703798799564800 : ℤ) := by decide +kernel
theorem trg99 : rows99.all targetCheck = true := by decide +kernel

def rows100 : List (List ℕ) := [[12,9,1],[12,10],[13,1,1,1,1,1,1,1,1,1],[13,2,1,1,1,1,1,1,1],[13,2,2,1,1,1,1,1],[13,2,2,2,1,1,1],[13,2,2,2,2,1],[13,3,1,1,1,1,1,1],[13,3,2,1,1,1,1],[13,3,2,2,1,1],[13,3,2,2,2],[13,3,3,1,1,1],[13,3,3,2,1],[13,3,3,3],[13,4,1,1,1,1,1],[13,4,2,1,1,1]]
theorem src100 : rows100.all sourceCheck = true := by decide +kernel
theorem norm100 : (rows100.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos100 : (rows100.map (finiteEnergyTerm 22 X true)).sum = (149866763703681024000 : ℤ) := by decide +kernel
theorem neg100 : (rows100.map (finiteEnergyTerm 22 X false)).sum = (149866763703681024000 : ℤ) := by decide +kernel
theorem trg100 : rows100.all targetCheck = true := by decide +kernel

def rows101 : List (List ℕ) := [[13,4,2,2,1],[13,4,3,1,1],[13,4,3,2],[13,4,4,1],[13,5,1,1,1,1],[13,5,2,1,1],[13,5,2,2],[13,5,3,1],[13,5,4],[13,6,1,1,1],[13,6,2,1],[13,6,3],[13,7,1,1],[13,7,2],[13,8,1],[13,9]]
theorem src101 : rows101.all sourceCheck = true := by decide +kernel
theorem norm101 : (rows101.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos101 : (rows101.map (finiteEnergyTerm 22 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg101 : (rows101.map (finiteEnergyTerm 22 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg101 : rows101.all targetCheck = true := by decide +kernel

def rows102 : List (List ℕ) := [[14,1,1,1,1,1,1,1,1],[14,2,1,1,1,1,1,1],[14,2,2,1,1,1,1],[14,2,2,2,1,1],[14,2,2,2,2],[14,3,1,1,1,1,1],[14,3,2,1,1,1],[14,3,2,2,1],[14,3,3,1,1],[14,3,3,2],[14,4,1,1,1,1],[14,4,2,1,1],[14,4,2,2],[14,4,3,1],[14,4,4],[14,5,1,1,1]]
theorem src102 : rows102.all sourceCheck = true := by decide +kernel
theorem norm102 : (rows102.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos102 : (rows102.map (finiteEnergyTerm 22 X true)).sum = (105510789405464002560000 : ℤ) := by decide +kernel
theorem neg102 : (rows102.map (finiteEnergyTerm 22 X false)).sum = (105510789405464002560000 : ℤ) := by decide +kernel
theorem trg102 : rows102.all targetCheck = true := by decide +kernel

def rows103 : List (List ℕ) := [[14,5,2,1],[14,5,3],[14,6,1,1],[14,6,2],[14,7,1],[14,8],[15,1,1,1,1,1,1,1],[15,2,1,1,1,1,1],[15,2,2,1,1,1],[15,2,2,2,1],[15,3,1,1,1,1],[15,3,2,1,1],[15,3,2,2],[15,3,3,1],[15,4,1,1,1],[15,4,2,1]]
theorem src103 : rows103.all sourceCheck = true := by decide +kernel
theorem norm103 : (rows103.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos103 : (rows103.map (finiteEnergyTerm 22 X true)).sum = (787565135789752320000 : ℤ) := by decide +kernel
theorem neg103 : (rows103.map (finiteEnergyTerm 22 X false)).sum = (787565135789752320000 : ℤ) := by decide +kernel
theorem trg103 : rows103.all targetCheck = true := by decide +kernel

def rows104 : List (List ℕ) := [[15,4,3],[15,5,1,1],[15,5,2],[15,6,1],[15,7],[16,1,1,1,1,1,1],[16,2,1,1,1,1],[16,2,2,1,1],[16,2,2,2],[16,3,1,1,1],[16,3,2,1],[16,3,3],[16,4,1,1],[16,4,2],[16,5,1],[16,6]]
theorem src104 : rows104.all sourceCheck = true := by decide +kernel
theorem norm104 : (rows104.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos104 : (rows104.map (finiteEnergyTerm 22 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg104 : (rows104.map (finiteEnergyTerm 22 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg104 : rows104.all targetCheck = true := by decide +kernel

def rows105 : List (List ℕ) := [[17,1,1,1,1,1],[17,2,1,1,1],[17,2,2,1],[17,3,1,1],[17,3,2],[17,4,1],[17,5],[18,1,1,1,1],[18,2,1,1],[18,2,2],[18,3,1],[18,4],[19,1,1,1],[19,2,1],[19,3],[20,1,1]]
theorem src105 : rows105.all sourceCheck = true := by decide +kernel
theorem norm105 : (rows105.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos105 : (rows105.map (finiteEnergyTerm 22 X true)).sum = (749333818518405120000 : ℤ) := by decide +kernel
theorem neg105 : (rows105.map (finiteEnergyTerm 22 X false)).sum = (749333818518405120000 : ℤ) := by decide +kernel
theorem trg105 : rows105.all targetCheck = true := by decide +kernel

def rows106 : List (List ℕ) := [[20,2],[21,1],[22]]
theorem src106 : rows106.all sourceCheck = true := by decide +kernel
theorem norm106 : (rows106.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos106 : (rows106.map (finiteEnergyTerm 22 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg106 : (rows106.map (finiteEnergyTerm 22 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg106 : rows106.all targetCheck = true := by decide +kernel


#print axioms trg106
end
end KiwiLean.S0047.FiniteAtlas22
