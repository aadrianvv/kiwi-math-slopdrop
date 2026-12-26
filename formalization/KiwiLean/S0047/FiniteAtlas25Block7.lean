import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows112 : List (List ℕ) := [[12,3,3,3,3,1],[12,4,1,1,1,1,1,1,1,1,1],[12,4,2,1,1,1,1,1,1,1],[12,4,2,2,1,1,1,1,1],[12,4,2,2,2,1,1,1],[12,4,2,2,2,2,1],[12,4,3,1,1,1,1,1,1],[12,4,3,2,1,1,1,1],[12,4,3,2,2,1,1],[12,4,3,2,2,2],[12,4,3,3,1,1,1],[12,4,3,3,2,1],[12,4,3,3,3],[12,4,4,1,1,1,1,1],[12,4,4,2,1,1,1],[12,4,4,2,2,1]]
theorem src112 : rows112.all sourceCheck = true := by decide +kernel
theorem norm112 : (rows112.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos112 : (rows112.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg112 : (rows112.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg112 : rows112.all targetCheck = true := by decide +kernel

def rows113 : List (List ℕ) := [[12,4,4,3,1,1],[12,4,4,3,2],[12,4,4,4,1],[12,5,1,1,1,1,1,1,1,1],[12,5,2,1,1,1,1,1,1],[12,5,2,2,1,1,1,1],[12,5,2,2,2,1,1],[12,5,2,2,2,2],[12,5,3,1,1,1,1,1],[12,5,3,2,1,1,1],[12,5,3,2,2,1],[12,5,3,3,1,1],[12,5,3,3,2],[12,5,4,1,1,1,1],[12,5,4,2,1,1],[12,5,4,2,2]]
theorem src113 : rows113.all sourceCheck = true := by decide +kernel
theorem norm113 : (rows113.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos113 : (rows113.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg113 : (rows113.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg113 : rows113.all targetCheck = true := by decide +kernel

def rows114 : List (List ℕ) := [[12,5,4,3,1],[12,5,4,4],[12,5,5,1,1,1],[12,5,5,2,1],[12,5,5,3],[12,6,1,1,1,1,1,1,1],[12,6,2,1,1,1,1,1],[12,6,2,2,1,1,1],[12,6,2,2,2,1],[12,6,3,1,1,1,1],[12,6,3,2,1,1],[12,6,3,2,2],[12,6,3,3,1],[12,6,4,1,1,1],[12,6,4,2,1],[12,6,4,3]]
theorem src114 : rows114.all sourceCheck = true := by decide +kernel
theorem norm114 : (rows114.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos114 : (rows114.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg114 : (rows114.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg114 : rows114.all targetCheck = true := by decide +kernel

def rows115 : List (List ℕ) := [[12,6,5,1,1],[12,6,5,2],[12,6,6,1],[12,7,1,1,1,1,1,1],[12,7,2,1,1,1,1],[12,7,2,2,1,1],[12,7,2,2,2],[12,7,3,1,1,1],[12,7,3,2,1],[12,7,3,3],[12,7,4,1,1],[12,7,4,2],[12,7,5,1],[12,7,6],[12,8,1,1,1,1,1],[12,8,2,1,1,1]]
theorem src115 : rows115.all sourceCheck = true := by decide +kernel
theorem norm115 : (rows115.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos115 : (rows115.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg115 : (rows115.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg115 : rows115.all targetCheck = true := by decide +kernel

def rows116 : List (List ℕ) := [[12,8,2,2,1],[12,8,3,1,1],[12,8,3,2],[12,8,4,1],[12,8,5],[12,9,1,1,1,1],[12,9,2,1,1],[12,9,2,2],[12,9,3,1],[12,9,4],[12,10,1,1,1],[12,10,2,1],[12,10,3],[12,11,1,1],[12,11,2],[12,12,1]]
theorem src116 : rows116.all sourceCheck = true := by decide +kernel
theorem norm116 : (rows116.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos116 : (rows116.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg116 : (rows116.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg116 : rows116.all targetCheck = true := by decide +kernel

def rows117 : List (List ℕ) := [[13,1,1,1,1,1,1,1,1,1,1,1,1],[13,2,1,1,1,1,1,1,1,1,1,1],[13,2,2,1,1,1,1,1,1,1,1],[13,2,2,2,1,1,1,1,1,1],[13,2,2,2,2,1,1,1,1],[13,2,2,2,2,2,1,1],[13,2,2,2,2,2,2],[13,3,1,1,1,1,1,1,1,1,1],[13,3,2,1,1,1,1,1,1,1],[13,3,2,2,1,1,1,1,1],[13,3,2,2,2,1,1,1],[13,3,2,2,2,2,1],[13,3,3,1,1,1,1,1,1],[13,3,3,2,1,1,1,1],[13,3,3,2,2,1,1],[13,3,3,2,2,2]]
theorem src117 : rows117.all sourceCheck = true := by decide +kernel
theorem norm117 : (rows117.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos117 : (rows117.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg117 : (rows117.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg117 : rows117.all targetCheck = true := by decide +kernel

def rows118 : List (List ℕ) := [[13,3,3,3,1,1,1],[13,3,3,3,2,1],[13,3,3,3,3],[13,4,1,1,1,1,1,1,1,1],[13,4,2,1,1,1,1,1,1],[13,4,2,2,1,1,1,1],[13,4,2,2,2,1,1],[13,4,2,2,2,2],[13,4,3,1,1,1,1,1],[13,4,3,2,1,1,1],[13,4,3,2,2,1],[13,4,3,3,1,1],[13,4,3,3,2],[13,4,4,1,1,1,1],[13,4,4,2,1,1],[13,4,4,2,2]]
theorem src118 : rows118.all sourceCheck = true := by decide +kernel
theorem norm118 : (rows118.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos118 : (rows118.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg118 : (rows118.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg118 : rows118.all targetCheck = true := by decide +kernel

def rows119 : List (List ℕ) := [[13,4,4,3,1],[13,4,4,4],[13,5,1,1,1,1,1,1,1],[13,5,2,1,1,1,1,1],[13,5,2,2,1,1,1],[13,5,2,2,2,1],[13,5,3,1,1,1,1],[13,5,3,2,1,1],[13,5,3,2,2],[13,5,3,3,1],[13,5,4,1,1,1],[13,5,4,2,1],[13,5,4,3],[13,5,5,1,1],[13,5,5,2],[13,6,1,1,1,1,1,1]]
theorem src119 : rows119.all sourceCheck = true := by decide +kernel
theorem norm119 : (rows119.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos119 : (rows119.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg119 : (rows119.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg119 : rows119.all targetCheck = true := by decide +kernel

def rows120 : List (List ℕ) := [[13,6,2,1,1,1,1],[13,6,2,2,1,1],[13,6,2,2,2],[13,6,3,1,1,1],[13,6,3,2,1],[13,6,3,3],[13,6,4,1,1],[13,6,4,2],[13,6,5,1],[13,6,6],[13,7,1,1,1,1,1],[13,7,2,1,1,1],[13,7,2,2,1],[13,7,3,1,1],[13,7,3,2],[13,7,4,1]]
theorem src120 : rows120.all sourceCheck = true := by decide +kernel
theorem norm120 : (rows120.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos120 : (rows120.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg120 : (rows120.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg120 : rows120.all targetCheck = true := by decide +kernel

def rows121 : List (List ℕ) := [[13,7,5],[13,8,1,1,1,1],[13,8,2,1,1],[13,8,2,2],[13,8,3,1],[13,8,4],[13,9,1,1,1],[13,9,2,1],[13,9,3],[13,10,1,1],[13,10,2],[13,11,1],[13,12],[14,1,1,1,1,1,1,1,1,1,1,1],[14,2,1,1,1,1,1,1,1,1,1],[14,2,2,1,1,1,1,1,1,1]]
theorem src121 : rows121.all sourceCheck = true := by decide +kernel
theorem norm121 : (rows121.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos121 : (rows121.map (finiteEnergyTerm 25 X true)).sum = (230228408093691000913920000 : ℤ) := by decide +kernel
theorem neg121 : (rows121.map (finiteEnergyTerm 25 X false)).sum = (230228408093691000913920000 : ℤ) := by decide +kernel
theorem trg121 : rows121.all targetCheck = true := by decide +kernel

def rows122 : List (List ℕ) := [[14,2,2,2,1,1,1,1,1],[14,2,2,2,2,1,1,1],[14,2,2,2,2,2,1],[14,3,1,1,1,1,1,1,1,1],[14,3,2,1,1,1,1,1,1],[14,3,2,2,1,1,1,1],[14,3,2,2,2,1,1],[14,3,2,2,2,2],[14,3,3,1,1,1,1,1],[14,3,3,2,1,1,1],[14,3,3,2,2,1],[14,3,3,3,1,1],[14,3,3,3,2],[14,4,1,1,1,1,1,1,1],[14,4,2,1,1,1,1,1],[14,4,2,2,1,1,1]]
theorem src122 : rows122.all sourceCheck = true := by decide +kernel
theorem norm122 : (rows122.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos122 : (rows122.map (finiteEnergyTerm 25 X true)).sum = (7770899723511192197529600000 : ℤ) := by decide +kernel
theorem neg122 : (rows122.map (finiteEnergyTerm 25 X false)).sum = (7770899723511192197529600000 : ℤ) := by decide +kernel
theorem trg122 : rows122.all targetCheck = true := by decide +kernel

def rows123 : List (List ℕ) := [[14,4,2,2,2,1],[14,4,3,1,1,1,1],[14,4,3,2,1,1],[14,4,3,2,2],[14,4,3,3,1],[14,4,4,1,1,1],[14,4,4,2,1],[14,4,4,3],[14,5,1,1,1,1,1,1],[14,5,2,1,1,1,1],[14,5,2,2,1,1],[14,5,2,2,2],[14,5,3,1,1,1],[14,5,3,2,1],[14,5,3,3],[14,5,4,1,1]]
theorem src123 : rows123.all sourceCheck = true := by decide +kernel
theorem norm123 : (rows123.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos123 : (rows123.map (finiteEnergyTerm 25 X true)).sum = (211622146927680144015360000 : ℤ) := by decide +kernel
theorem neg123 : (rows123.map (finiteEnergyTerm 25 X false)).sum = (211622146927680144015360000 : ℤ) := by decide +kernel
theorem trg123 : rows123.all targetCheck = true := by decide +kernel

def rows124 : List (List ℕ) := [[14,5,4,2],[14,5,5,1],[14,6,1,1,1,1,1],[14,6,2,1,1,1],[14,6,2,2,1],[14,6,3,1,1],[14,6,3,2],[14,6,4,1],[14,6,5],[14,7,1,1,1,1],[14,7,2,1,1],[14,7,2,2],[14,7,3,1],[14,7,4],[14,8,1,1,1],[14,8,2,1]]
theorem src124 : rows124.all sourceCheck = true := by decide +kernel
theorem norm124 : (rows124.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos124 : (rows124.map (finiteEnergyTerm 25 X true)).sum = (31039303036368998891520000 : ℤ) := by decide +kernel
theorem neg124 : (rows124.map (finiteEnergyTerm 25 X false)).sum = (31039303036368998891520000 : ℤ) := by decide +kernel
theorem trg124 : rows124.all targetCheck = true := by decide +kernel

def rows125 : List (List ℕ) := [[14,8,3],[14,9,1,1],[14,9,2],[14,10,1],[14,11],[15,1,1,1,1,1,1,1,1,1,1],[15,2,1,1,1,1,1,1,1,1],[15,2,2,1,1,1,1,1,1],[15,2,2,2,1,1,1,1],[15,2,2,2,2,1,1],[15,2,2,2,2,2],[15,3,1,1,1,1,1,1,1],[15,3,2,1,1,1,1,1],[15,3,2,2,1,1,1],[15,3,2,2,2,1],[15,3,3,1,1,1,1]]
theorem src125 : rows125.all sourceCheck = true := by decide +kernel
theorem norm125 : (rows125.map (sourceTerm 25 X)).sum = (325653341015541547008000 : ℤ) := by decide +kernel
theorem pos125 : (rows125.map (finiteEnergyTerm 25 X true)).sum = (100893500541812328294776832000 : ℤ) := by decide +kernel
theorem neg125 : (rows125.map (finiteEnergyTerm 25 X false)).sum = (101379585425537203729072128000 : ℤ) := by decide +kernel
theorem trg125 : rows125.all targetCheck = true := by decide +kernel

def rows126 : List (List ℕ) := [[15,3,3,2,1,1],[15,3,3,2,2],[15,3,3,3,1],[15,4,1,1,1,1,1,1],[15,4,2,1,1,1,1],[15,4,2,2,1,1],[15,4,2,2,2],[15,4,3,1,1,1],[15,4,3,2,1],[15,4,3,3],[15,4,4,1,1],[15,4,4,2],[15,5,1,1,1,1,1],[15,5,2,1,1,1],[15,5,2,2,1],[15,5,3,1,1]]
theorem src126 : rows126.all sourceCheck = true := by decide +kernel
theorem norm126 : (rows126.map (sourceTerm 25 X)).sum = (477975065038940012544000 : ℤ) := by decide +kernel
theorem pos126 : (rows126.map (finiteEnergyTerm 25 X true)).sum = (19560210353901237436416000 : ℤ) := by decide +kernel
theorem neg126 : (rows126.map (finiteEnergyTerm 25 X false)).sum = (18677794849213963567104000 : ℤ) := by decide +kernel
theorem trg126 : rows126.all targetCheck = true := by decide +kernel

def rows127 : List (List ℕ) := [[15,5,3,2],[15,5,4,1],[15,5,5],[15,6,1,1,1,1],[15,6,2,1,1],[15,6,2,2],[15,6,3,1],[15,6,4],[15,7,1,1,1],[15,7,2,1],[15,7,3],[15,8,1,1],[15,8,2],[15,9,1],[15,10],[16,1,1,1,1,1,1,1,1,1]]
theorem src127 : rows127.all sourceCheck = true := by decide +kernel
theorem norm127 : (rows127.map (sourceTerm 25 X)).sum = (230452263500917506048000 : ℤ) := by decide +kernel
theorem pos127 : (rows127.map (finiteEnergyTerm 25 X true)).sum = (4546015591112116273152000 : ℤ) := by decide +kernel
theorem neg127 : (rows127.map (finiteEnergyTerm 25 X false)).sum = (3293300722850718547968000 : ℤ) := by decide +kernel
theorem trg127 : rows127.all targetCheck = true := by decide +kernel

def rows128 : List (List ℕ) := [[16,2,1,1,1,1,1,1,1],[16,2,2,1,1,1,1,1],[16,2,2,2,1,1,1],[16,2,2,2,2,1],[16,3,1,1,1,1,1,1],[16,3,2,1,1,1,1],[16,3,2,2,1,1],[16,3,2,2,2],[16,3,3,1,1,1],[16,3,3,2,1],[16,3,3,3],[16,4,1,1,1,1,1],[16,4,2,1,1,1],[16,4,2,2,1],[16,4,3,1,1],[16,4,3,2]]
theorem src128 : rows128.all sourceCheck = true := by decide +kernel
theorem norm128 : (rows128.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos128 : (rows128.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg128 : (rows128.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg128 : rows128.all targetCheck = true := by decide +kernel

def rows129 : List (List ℕ) := [[16,4,4,1],[16,5,1,1,1,1],[16,5,2,1,1],[16,5,2,2],[16,5,3,1],[16,5,4],[16,6,1,1,1],[16,6,2,1],[16,6,3],[16,7,1,1],[16,7,2],[16,8,1],[16,9],[17,1,1,1,1,1,1,1,1],[17,2,1,1,1,1,1,1],[17,2,2,1,1,1,1]]
theorem src129 : rows129.all sourceCheck = true := by decide +kernel
theorem norm129 : (rows129.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos129 : (rows129.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg129 : (rows129.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg129 : rows129.all targetCheck = true := by decide +kernel

def rows130 : List (List ℕ) := [[17,2,2,2,1,1],[17,2,2,2,2],[17,3,1,1,1,1,1],[17,3,2,1,1,1],[17,3,2,2,1],[17,3,3,1,1],[17,3,3,2],[17,4,1,1,1,1],[17,4,2,1,1],[17,4,2,2],[17,4,3,1],[17,4,4],[17,5,1,1,1],[17,5,2,1],[17,5,3],[17,6,1,1]]
theorem src130 : rows130.all sourceCheck = true := by decide +kernel
theorem norm130 : (rows130.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos130 : (rows130.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg130 : (rows130.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg130 : rows130.all targetCheck = true := by decide +kernel

def rows131 : List (List ℕ) := [[17,6,2],[17,7,1],[17,8],[18,1,1,1,1,1,1,1],[18,2,1,1,1,1,1],[18,2,2,1,1,1],[18,2,2,2,1],[18,3,1,1,1,1],[18,3,2,1,1],[18,3,2,2],[18,3,3,1],[18,4,1,1,1],[18,4,2,1],[18,4,3],[18,5,1,1],[18,5,2]]
theorem src131 : rows131.all sourceCheck = true := by decide +kernel
theorem norm131 : (rows131.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos131 : (rows131.map (finiteEnergyTerm 25 X true)).sum = (76489141589335867392000000 : ℤ) := by decide +kernel
theorem neg131 : (rows131.map (finiteEnergyTerm 25 X false)).sum = (76489141589335867392000000 : ℤ) := by decide +kernel
theorem trg131 : rows131.all targetCheck = true := by decide +kernel

def rows132 : List (List ℕ) := [[18,6,1],[18,7],[19,1,1,1,1,1,1],[19,2,1,1,1,1],[19,2,2,1,1],[19,2,2,2],[19,3,1,1,1],[19,3,2,1],[19,3,3],[19,4,1,1],[19,4,2],[19,5,1],[19,6],[20,1,1,1,1,1],[20,2,1,1,1],[20,2,2,1]]
theorem src132 : rows132.all sourceCheck = true := by decide +kernel
theorem norm132 : (rows132.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos132 : (rows132.map (finiteEnergyTerm 25 X true)).sum = (2790376409911394304000000 : ℤ) := by decide +kernel
theorem neg132 : (rows132.map (finiteEnergyTerm 25 X false)).sum = (2790376409911394304000000 : ℤ) := by decide +kernel
theorem trg132 : rows132.all targetCheck = true := by decide +kernel

def rows133 : List (List ℕ) := [[20,3,1,1],[20,3,2],[20,4,1],[20,5],[21,1,1,1,1],[21,2,1,1],[21,2,2],[21,3,1],[21,4],[22,1,1,1],[22,2,1],[22,3],[23,1,1],[23,2],[24,1],[25]]
theorem src133 : rows133.all sourceCheck = true := by decide +kernel
theorem norm133 : (rows133.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos133 : (rows133.map (finiteEnergyTerm 25 X true)).sum = (8460660023635083264000000 : ℤ) := by decide +kernel
theorem neg133 : (rows133.map (finiteEnergyTerm 25 X false)).sum = (8460660023635083264000000 : ℤ) := by decide +kernel
theorem trg133 : rows133.all targetCheck = true := by decide +kernel


#print axioms trg133
end
end KiwiLean.S0047.FiniteAtlas25
