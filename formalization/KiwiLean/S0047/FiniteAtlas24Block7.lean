import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows112 : List (List ℕ) := [[11,5,4,3,1],[11,5,4,4],[11,5,5,1,1,1],[11,5,5,2,1],[11,5,5,3],[11,6,1,1,1,1,1,1,1],[11,6,2,1,1,1,1,1],[11,6,2,2,1,1,1],[11,6,2,2,2,1],[11,6,3,1,1,1,1],[11,6,3,2,1,1],[11,6,3,2,2],[11,6,3,3,1],[11,6,4,1,1,1],[11,6,4,2,1],[11,6,4,3]]
theorem src112 : rows112.all sourceCheck = true := by decide +kernel
theorem norm112 : (rows112.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos112 : (rows112.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg112 : (rows112.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg112 : rows112.all targetCheck = true := by decide +kernel

def rows113 : List (List ℕ) := [[11,6,5,1,1],[11,6,5,2],[11,6,6,1],[11,7,1,1,1,1,1,1],[11,7,2,1,1,1,1],[11,7,2,2,1,1],[11,7,2,2,2],[11,7,3,1,1,1],[11,7,3,2,1],[11,7,3,3],[11,7,4,1,1],[11,7,4,2],[11,7,5,1],[11,7,6],[11,8,1,1,1,1,1],[11,8,2,1,1,1]]
theorem src113 : rows113.all sourceCheck = true := by decide +kernel
theorem norm113 : (rows113.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos113 : (rows113.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg113 : (rows113.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg113 : rows113.all targetCheck = true := by decide +kernel

def rows114 : List (List ℕ) := [[11,8,2,2,1],[11,8,3,1,1],[11,8,3,2],[11,8,4,1],[11,8,5],[11,9,1,1,1,1],[11,9,2,1,1],[11,9,2,2],[11,9,3,1],[11,9,4],[11,10,1,1,1],[11,10,2,1],[11,10,3],[11,11,1,1],[11,11,2],[12,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src114 : rows114.all sourceCheck = true := by decide +kernel
theorem norm114 : (rows114.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos114 : (rows114.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg114 : (rows114.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg114 : rows114.all targetCheck = true := by decide +kernel

def rows115 : List (List ℕ) := [[12,2,1,1,1,1,1,1,1,1,1,1],[12,2,2,1,1,1,1,1,1,1,1],[12,2,2,2,1,1,1,1,1,1],[12,2,2,2,2,1,1,1,1],[12,2,2,2,2,2,1,1],[12,2,2,2,2,2,2],[12,3,1,1,1,1,1,1,1,1,1],[12,3,2,1,1,1,1,1,1,1],[12,3,2,2,1,1,1,1,1],[12,3,2,2,2,1,1,1],[12,3,2,2,2,2,1],[12,3,3,1,1,1,1,1,1],[12,3,3,2,1,1,1,1],[12,3,3,2,2,1,1],[12,3,3,2,2,2],[12,3,3,3,1,1,1]]
theorem src115 : rows115.all sourceCheck = true := by decide +kernel
theorem norm115 : (rows115.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos115 : (rows115.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg115 : (rows115.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg115 : rows115.all targetCheck = true := by decide +kernel

def rows116 : List (List ℕ) := [[12,3,3,3,2,1],[12,3,3,3,3],[12,4,1,1,1,1,1,1,1,1],[12,4,2,1,1,1,1,1,1],[12,4,2,2,1,1,1,1],[12,4,2,2,2,1,1],[12,4,2,2,2,2],[12,4,3,1,1,1,1,1],[12,4,3,2,1,1,1],[12,4,3,2,2,1],[12,4,3,3,1,1],[12,4,3,3,2],[12,4,4,1,1,1,1],[12,4,4,2,1,1],[12,4,4,2,2],[12,4,4,3,1]]
theorem src116 : rows116.all sourceCheck = true := by decide +kernel
theorem norm116 : (rows116.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos116 : (rows116.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg116 : (rows116.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg116 : rows116.all targetCheck = true := by decide +kernel

def rows117 : List (List ℕ) := [[12,4,4,4],[12,5,1,1,1,1,1,1,1],[12,5,2,1,1,1,1,1],[12,5,2,2,1,1,1],[12,5,2,2,2,1],[12,5,3,1,1,1,1],[12,5,3,2,1,1],[12,5,3,2,2],[12,5,3,3,1],[12,5,4,1,1,1],[12,5,4,2,1],[12,5,4,3],[12,5,5,1,1],[12,5,5,2],[12,6,1,1,1,1,1,1],[12,6,2,1,1,1,1]]
theorem src117 : rows117.all sourceCheck = true := by decide +kernel
theorem norm117 : (rows117.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos117 : (rows117.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg117 : (rows117.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg117 : rows117.all targetCheck = true := by decide +kernel

def rows118 : List (List ℕ) := [[12,6,2,2,1,1],[12,6,2,2,2],[12,6,3,1,1,1],[12,6,3,2,1],[12,6,3,3],[12,6,4,1,1],[12,6,4,2],[12,6,5,1],[12,6,6],[12,7,1,1,1,1,1],[12,7,2,1,1,1],[12,7,2,2,1],[12,7,3,1,1],[12,7,3,2],[12,7,4,1],[12,7,5]]
theorem src118 : rows118.all sourceCheck = true := by decide +kernel
theorem norm118 : (rows118.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos118 : (rows118.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg118 : (rows118.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg118 : rows118.all targetCheck = true := by decide +kernel

def rows119 : List (List ℕ) := [[12,8,1,1,1,1],[12,8,2,1,1],[12,8,2,2],[12,8,3,1],[12,8,4],[12,9,1,1,1],[12,9,2,1],[12,9,3],[12,10,1,1],[12,10,2],[12,11,1],[12,12],[13,1,1,1,1,1,1,1,1,1,1,1],[13,2,1,1,1,1,1,1,1,1,1],[13,2,2,1,1,1,1,1,1,1],[13,2,2,2,1,1,1,1,1]]
theorem src119 : rows119.all sourceCheck = true := by decide +kernel
theorem norm119 : (rows119.map (sourceTerm 24 X)).sum = (1857936148047337881600 : ℤ) := by decide +kernel
theorem pos119 : (rows119.map (finiteEnergyTerm 24 X true)).sum = (2399517785269975160822169600 : ℤ) := by decide +kernel
theorem neg119 : (rows119.map (finiteEnergyTerm 24 X false)).sum = (2390688872694454211208806400 : ℤ) := by decide +kernel
theorem trg119 : rows119.all targetCheck = true := by decide +kernel

def rows120 : List (List ℕ) := [[13,2,2,2,2,1,1,1],[13,2,2,2,2,2,1],[13,3,1,1,1,1,1,1,1,1],[13,3,2,1,1,1,1,1,1],[13,3,2,2,1,1,1,1],[13,3,2,2,2,1,1],[13,3,2,2,2,2],[13,3,3,1,1,1,1,1],[13,3,3,2,1,1,1],[13,3,3,2,2,1],[13,3,3,3,1,1],[13,3,3,3,2],[13,4,1,1,1,1,1,1,1],[13,4,2,1,1,1,1,1],[13,4,2,2,1,1,1],[13,4,2,2,2,1]]
theorem src120 : rows120.all sourceCheck = true := by decide +kernel
theorem norm120 : (rows120.map (sourceTerm 24 X)).sum = (13835090276743938048000 : ℤ) := by decide +kernel
theorem pos120 : (rows120.map (finiteEnergyTerm 24 X true)).sum = (81762769925073182195712000 : ℤ) := by decide +kernel
theorem neg120 : (rows120.map (finiteEnergyTerm 24 X false)).sum = (70196520818476837306368000 : ℤ) := by decide +kernel
theorem trg120 : rows120.all targetCheck = true := by decide +kernel

def rows121 : List (List ℕ) := [[13,4,3,1,1,1,1],[13,4,3,2,1,1],[13,4,3,2,2],[13,4,3,3,1],[13,4,4,1,1,1],[13,4,4,2,1],[13,4,4,3],[13,5,1,1,1,1,1,1],[13,5,2,1,1,1,1],[13,5,2,2,1,1],[13,5,2,2,2],[13,5,3,1,1,1],[13,5,3,2,1],[13,5,3,3],[13,5,4,1,1],[13,5,4,2]]
theorem src121 : rows121.all sourceCheck = true := by decide +kernel
theorem norm121 : (rows121.map (sourceTerm 24 X)).sum = (21397515393107872972800 : ℤ) := by decide +kernel
theorem pos121 : (rows121.map (finiteEnergyTerm 24 X true)).sum = (2300352221759429659852800 : ℤ) := by decide +kernel
theorem neg121 : (rows121.map (finiteEnergyTerm 24 X false)).sum = (1828811436442167685939200 : ℤ) := by decide +kernel
theorem trg121 : rows121.all targetCheck = true := by decide +kernel

def rows122 : List (List ℕ) := [[13,5,5,1],[13,6,1,1,1,1,1],[13,6,2,1,1,1],[13,6,2,2,1],[13,6,3,1,1],[13,6,3,2],[13,6,4,1],[13,6,5],[13,7,1,1,1,1],[13,7,2,1,1],[13,7,2,2],[13,7,3,1],[13,7,4],[13,8,1,1,1],[13,8,2,1],[13,8,3]]
theorem src122 : rows122.all sourceCheck = true := by decide +kernel
theorem norm122 : (rows122.map (sourceTerm 24 X)).sum = (10636258315426961817600 : ℤ) := by decide +kernel
theorem pos122 : (rows122.map (finiteEnergyTerm 24 X true)).sum = (102680801429698746777600 : ℤ) := by decide +kernel
theorem neg122 : (rows122.map (finiteEnergyTerm 24 X false)).sum = (160498410734070949478400 : ℤ) := by decide +kernel
theorem trg122 : rows122.all targetCheck = true := by decide +kernel

def rows123 : List (List ℕ) := [[13,9,1,1],[13,9,2],[13,10,1],[13,11],[14,1,1,1,1,1,1,1,1,1,1],[14,2,1,1,1,1,1,1,1,1],[14,2,2,1,1,1,1,1,1],[14,2,2,2,1,1,1,1],[14,2,2,2,2,1,1],[14,2,2,2,2,2],[14,3,1,1,1,1,1,1,1],[14,3,2,1,1,1,1,1],[14,3,2,2,1,1,1],[14,3,2,2,2,1],[14,3,3,1,1,1,1],[14,3,3,2,1,1]]
theorem src123 : rows123.all sourceCheck = true := by decide +kernel
theorem norm123 : (rows123.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos123 : (rows123.map (finiteEnergyTerm 24 X true)).sum = (391831876548225628294348800 : ℤ) := by decide +kernel
theorem neg123 : (rows123.map (finiteEnergyTerm 24 X false)).sum = (391831876548225628294348800 : ℤ) := by decide +kernel
theorem trg123 : rows123.all targetCheck = true := by decide +kernel

def rows124 : List (List ℕ) := [[14,3,3,2,2],[14,3,3,3,1],[14,4,1,1,1,1,1,1],[14,4,2,1,1,1,1],[14,4,2,2,1,1],[14,4,2,2,2],[14,4,3,1,1,1],[14,4,3,2,1],[14,4,3,3],[14,4,4,1,1],[14,4,4,2],[14,5,1,1,1,1,1],[14,5,2,1,1,1],[14,5,2,2,1],[14,5,3,1,1],[14,5,3,2]]
theorem src124 : rows124.all sourceCheck = true := by decide +kernel
theorem norm124 : (rows124.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos124 : (rows124.map (finiteEnergyTerm 24 X true)).sum = (5303061125099959379558400 : ℤ) := by decide +kernel
theorem neg124 : (rows124.map (finiteEnergyTerm 24 X false)).sum = (5303061125099959379558400 : ℤ) := by decide +kernel
theorem trg124 : rows124.all targetCheck = true := by decide +kernel

def rows125 : List (List ℕ) := [[14,5,4,1],[14,5,5],[14,6,1,1,1,1],[14,6,2,1,1],[14,6,2,2],[14,6,3,1],[14,6,4],[14,7,1,1,1],[14,7,2,1],[14,7,3],[14,8,1,1],[14,8,2],[14,9,1],[14,10],[15,1,1,1,1,1,1,1,1,1],[15,2,1,1,1,1,1,1,1]]
theorem src125 : rows125.all sourceCheck = true := by decide +kernel
theorem norm125 : (rows125.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos125 : (rows125.map (finiteEnergyTerm 24 X true)).sum = (857485015619897445580800 : ℤ) := by decide +kernel
theorem neg125 : (rows125.map (finiteEnergyTerm 24 X false)).sum = (857485015619897445580800 : ℤ) := by decide +kernel
theorem trg125 : rows125.all targetCheck = true := by decide +kernel

def rows126 : List (List ℕ) := [[15,2,2,1,1,1,1,1],[15,2,2,2,1,1,1],[15,2,2,2,2,1],[15,3,1,1,1,1,1,1],[15,3,2,1,1,1,1],[15,3,2,2,1,1],[15,3,2,2,2],[15,3,3,1,1,1],[15,3,3,2,1],[15,3,3,3],[15,4,1,1,1,1,1],[15,4,2,1,1,1],[15,4,2,2,1],[15,4,3,1,1],[15,4,3,2],[15,4,4,1]]
theorem src126 : rows126.all sourceCheck = true := by decide +kernel
theorem norm126 : (rows126.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos126 : (rows126.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg126 : (rows126.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg126 : rows126.all targetCheck = true := by decide +kernel

def rows127 : List (List ℕ) := [[15,5,1,1,1,1],[15,5,2,1,1],[15,5,2,2],[15,5,3,1],[15,5,4],[15,6,1,1,1],[15,6,2,1],[15,6,3],[15,7,1,1],[15,7,2],[15,8,1],[15,9],[16,1,1,1,1,1,1,1,1],[16,2,1,1,1,1,1,1],[16,2,2,1,1,1,1],[16,2,2,2,1,1]]
theorem src127 : rows127.all sourceCheck = true := by decide +kernel
theorem norm127 : (rows127.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos127 : (rows127.map (finiteEnergyTerm 24 X true)).sum = (20535041689061624524800000 : ℤ) := by decide +kernel
theorem neg127 : (rows127.map (finiteEnergyTerm 24 X false)).sum = (20535041689061624524800000 : ℤ) := by decide +kernel
theorem trg127 : rows127.all targetCheck = true := by decide +kernel

def rows128 : List (List ℕ) := [[16,2,2,2,2],[16,3,1,1,1,1,1],[16,3,2,1,1,1],[16,3,2,2,1],[16,3,3,1,1],[16,3,3,2],[16,4,1,1,1,1],[16,4,2,1,1],[16,4,2,2],[16,4,3,1],[16,4,4],[16,5,1,1,1],[16,5,2,1],[16,5,3],[16,6,1,1],[16,6,2]]
theorem src128 : rows128.all sourceCheck = true := by decide +kernel
theorem norm128 : (rows128.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos128 : (rows128.map (finiteEnergyTerm 24 X true)).sum = (4028067358127515422720000 : ℤ) := by decide +kernel
theorem neg128 : (rows128.map (finiteEnergyTerm 24 X false)).sum = (4028067358127515422720000 : ℤ) := by decide +kernel
theorem trg128 : rows128.all targetCheck = true := by decide +kernel

def rows129 : List (List ℕ) := [[16,7,1],[16,8],[17,1,1,1,1,1,1,1],[17,2,1,1,1,1,1],[17,2,2,1,1,1],[17,2,2,2,1],[17,3,1,1,1,1],[17,3,2,1,1],[17,3,2,2],[17,3,3,1],[17,4,1,1,1],[17,4,2,1],[17,4,3],[17,5,1,1],[17,5,2],[17,6,1]]
theorem src129 : rows129.all sourceCheck = true := by decide +kernel
theorem norm129 : (rows129.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos129 : (rows129.map (finiteEnergyTerm 24 X true)).sum = (99714921707127767040000 : ℤ) := by decide +kernel
theorem neg129 : (rows129.map (finiteEnergyTerm 24 X false)).sum = (99714921707127767040000 : ℤ) := by decide +kernel
theorem trg129 : rows129.all targetCheck = true := by decide +kernel

def rows130 : List (List ℕ) := [[17,7],[18,1,1,1,1,1,1],[18,2,1,1,1,1],[18,2,2,1,1],[18,2,2,2],[18,3,1,1,1],[18,3,2,1],[18,3,3],[18,4,1,1],[18,4,2],[18,5,1],[18,6],[19,1,1,1,1,1],[19,2,1,1,1],[19,2,2,1],[19,3,1,1]]
theorem src130 : rows130.all sourceCheck = true := by decide +kernel
theorem norm130 : (rows130.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos130 : (rows130.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg130 : (rows130.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg130 : rows130.all targetCheck = true := by decide +kernel

def rows131 : List (List ℕ) := [[19,3,2],[19,4,1],[19,5],[20,1,1,1,1],[20,2,1,1],[20,2,2],[20,3,1],[20,4],[21,1,1,1],[21,2,1],[21,3],[22,1,1],[22,2],[23,1],[24]]
theorem src131 : rows131.all sourceCheck = true := by decide +kernel
theorem norm131 : (rows131.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos131 : (rows131.map (finiteEnergyTerm 24 X true)).sum = (372269041039943663616000 : ℤ) := by decide +kernel
theorem neg131 : (rows131.map (finiteEnergyTerm 24 X false)).sum = (372269041039943663616000 : ℤ) := by decide +kernel
theorem trg131 : rows131.all targetCheck = true := by decide +kernel


#print axioms trg131
end
end KiwiLean.S0047.FiniteAtlas24
