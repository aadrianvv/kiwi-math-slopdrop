import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows65 : List (List ℕ) := [[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1,1,1],[7,2,2,2,2,2,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1]]
theorem src65 : rows65.all sourceCheck = true := by decide +kernel
theorem norm65 : (rows65.map (sourceTerm 22 X)).sum = (5457456177997824000 : ℤ) := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 22 X true)).sum = (187988939736194736082944000 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 22 X false)).sum = (197013389272131937849344000 : ℤ) := by decide +kernel
theorem trg65 : rows65.all targetCheck = true := by decide +kernel

def rows66 : List (List ℕ) := [[7,2,2,2,2,2,2,2,1],[7,3,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1],[7,3,2,2,2,2,2,1,1],[7,3,2,2,2,2,2,2],[7,3,3,1,1,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1],[7,3,3,2,2,2,1,1,1],[7,3,3,2,2,2,2,1],[7,3,3,3,1,1,1,1,1,1],[7,3,3,3,2,1,1,1,1]]
theorem src66 : rows66.all sourceCheck = true := by decide +kernel
theorem norm66 : (rows66.map (sourceTerm 22 X)).sum = (23800604063588352000 : ℤ) := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 22 X true)).sum = (99602774989395633027072000 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 22 X false)).sum = (99454636358467601283072000 : ℤ) := by decide +kernel
theorem trg66 : rows66.all targetCheck = true := by decide +kernel

def rows67 : List (List ℕ) := [[7,3,3,3,2,2,1,1],[7,3,3,3,2,2,2],[7,3,3,3,3,1,1,1],[7,3,3,3,3,2,1],[7,3,3,3,3,3],[7,4,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1,1,1],[7,4,2,2,2,1,1,1,1,1],[7,4,2,2,2,2,1,1,1],[7,4,2,2,2,2,2,1],[7,4,3,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1],[7,4,3,2,2,1,1,1,1],[7,4,3,2,2,2,1,1],[7,4,3,2,2,2,2]]
theorem src67 : rows67.all sourceCheck = true := by decide +kernel
theorem norm67 : (rows67.map (sourceTerm 22 X)).sum = (34004632750792704000 : ℤ) := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 22 X true)).sum = (1831729521879052443648000 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 22 X false)).sum = (1947868844041905168384000 : ℤ) := by decide +kernel
theorem trg67 : rows67.all targetCheck = true := by decide +kernel

def rows68 : List (List ℕ) := [[7,4,3,3,1,1,1,1,1],[7,4,3,3,2,1,1,1],[7,4,3,3,2,2,1],[7,4,3,3,3,1,1],[7,4,3,3,3,2],[7,4,4,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1],[7,4,4,2,2,1,1,1],[7,4,4,2,2,2,1],[7,4,4,3,1,1,1,1],[7,4,4,3,2,1,1],[7,4,4,3,2,2],[7,4,4,3,3,1],[7,4,4,4,1,1,1],[7,4,4,4,2,1],[7,4,4,4,3]]
theorem src68 : rows68.all sourceCheck = true := by decide +kernel
theorem norm68 : (rows68.map (sourceTerm 22 X)).sum = (24114049375223808000 : ℤ) := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 22 X true)).sum = (9339471857228857344000 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 22 X false)).sum = (5098457672571174912000 : ℤ) := by decide +kernel
theorem trg68 : rows68.all targetCheck = true := by decide +kernel

def rows69 : List (List ℕ) := [[7,5,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1],[7,5,2,2,2,2,1,1],[7,5,2,2,2,2,2],[7,5,3,1,1,1,1,1,1,1],[7,5,3,2,1,1,1,1,1],[7,5,3,2,2,1,1,1],[7,5,3,2,2,2,1],[7,5,3,3,1,1,1,1],[7,5,3,3,2,1,1],[7,5,3,3,2,2],[7,5,3,3,3,1],[7,5,4,1,1,1,1,1,1],[7,5,4,2,1,1,1,1]]
theorem src69 : rows69.all sourceCheck = true := by decide +kernel
theorem norm69 : (rows69.map (sourceTerm 22 X)).sum = (23193665811283968000 : ℤ) := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 22 X true)).sum = (2232065623014723944448000 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 22 X false)).sum = (2208871957203439976448000 : ℤ) := by decide +kernel
theorem trg69 : rows69.all targetCheck = true := by decide +kernel

def rows70 : List (List ℕ) := [[7,5,4,2,2,1,1],[7,5,4,2,2,2],[7,5,4,3,1,1,1],[7,5,4,3,2,1],[7,5,4,3,3],[7,5,4,4,1,1],[7,5,4,4,2],[7,5,5,1,1,1,1,1],[7,5,5,2,1,1,1],[7,5,5,2,2,1],[7,5,5,3,1,1],[7,5,5,3,2],[7,5,5,4,1],[7,5,5,5],[7,6,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1]]
theorem src70 : rows70.all sourceCheck = true := by decide +kernel
theorem norm70 : (rows70.map (sourceTerm 22 X)).sum = (23236145052696576000 : ℤ) := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 22 X true)).sum = (17048448831570444288000 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 22 X false)).sum = (22947286211090841600000 : ℤ) := by decide +kernel
theorem trg70 : rows70.all targetCheck = true := by decide +kernel

def rows71 : List (List ℕ) := [[7,6,2,2,1,1,1,1,1],[7,6,2,2,2,1,1,1],[7,6,2,2,2,2,1],[7,6,3,1,1,1,1,1,1],[7,6,3,2,1,1,1,1],[7,6,3,2,2,1,1],[7,6,3,2,2,2],[7,6,3,3,1,1,1],[7,6,3,3,2,1],[7,6,3,3,3],[7,6,4,1,1,1,1,1],[7,6,4,2,1,1,1],[7,6,4,2,2,1],[7,6,4,3,1,1],[7,6,4,3,2],[7,6,4,4,1]]
theorem src71 : rows71.all sourceCheck = true := by decide +kernel
theorem norm71 : (rows71.map (sourceTerm 22 X)).sum = (40737592514691072000 : ℤ) := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 22 X true)).sum = (18020883625987866624000 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 22 X false)).sum = (13767522141826252800000 : ℤ) := by decide +kernel
theorem trg71 : rows71.all targetCheck = true := by decide +kernel

def rows72 : List (List ℕ) := [[7,6,5,1,1,1,1],[7,6,5,2,1,1],[7,6,5,2,2],[7,6,5,3,1],[7,6,5,4],[7,6,6,1,1,1],[7,6,6,2,1],[7,6,6,3],[7,7,1,1,1,1,1,1,1,1],[7,7,2,1,1,1,1,1,1],[7,7,2,2,1,1,1,1],[7,7,2,2,2,1,1],[7,7,2,2,2,2],[7,7,3,1,1,1,1,1],[7,7,3,2,1,1,1],[7,7,3,2,2,1]]
theorem src72 : rows72.all sourceCheck = true := by decide +kernel
theorem norm72 : (rows72.map (sourceTerm 22 X)).sum = (60678562126381056000 : ℤ) := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 22 X true)).sum = (1309305756150515515392000 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 22 X false)).sum = (1333154524685938606080000 : ℤ) := by decide +kernel
theorem trg72 : rows72.all targetCheck = true := by decide +kernel

def rows73 : List (List ℕ) := [[7,7,3,3,1,1],[7,7,3,3,2],[7,7,4,1,1,1,1],[7,7,4,2,1,1],[7,7,4,2,2],[7,7,4,3,1],[7,7,4,4],[7,7,5,1,1,1],[7,7,5,2,1],[7,7,5,3],[7,7,6,1,1],[7,7,6,2],[7,7,7,1]]
theorem src73 : rows73.all sourceCheck = true := by decide +kernel
theorem norm73 : (rows73.map (sourceTerm 22 X)).sum = (57255948961136640000 : ℤ) := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 22 X true)).sum = (1671345753379061760000 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 22 X false)).sum = (1148486976220446720000 : ℤ) := by decide +kernel
theorem trg73 : rows73.all targetCheck = true := by decide +kernel

def rows74 : List (List ℕ) := [[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src74 : rows74.all sourceCheck = true := by decide +kernel
theorem norm74 : (rows74.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 22 X true)).sum = (23133422523462451200 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 22 X false)).sum = (23133422523462451200 : ℤ) := by decide +kernel
theorem trg74 : rows74.all targetCheck = true := by decide +kernel

def rows75 : List (List ℕ) := [[8,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1],[8,2,2,2,2,2,2,1,1],[8,2,2,2,2,2,2,2],[8,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem src75 : rows75.all sourceCheck = true := by decide +kernel
theorem norm75 : (rows75.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 22 X true)).sum = (55299974753979563979571200 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 22 X false)).sum = (55299974753979563979571200 : ℤ) := by decide +kernel
theorem trg75 : rows75.all targetCheck = true := by decide +kernel

def rows76 : List (List ℕ) := [[8,3,2,1,1,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1],[8,3,2,2,2,2,1,1,1],[8,3,2,2,2,2,2,1],[8,3,3,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1],[8,3,3,2,2,2,1,1],[8,3,3,2,2,2,2],[8,3,3,3,1,1,1,1,1],[8,3,3,3,2,1,1,1],[8,3,3,3,2,2,1],[8,3,3,3,3,1,1],[8,3,3,3,3,2],[8,4,1,1,1,1,1,1,1,1,1,1]]
theorem src76 : rows76.all sourceCheck = true := by decide +kernel
theorem norm76 : (rows76.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 22 X true)).sum = (501277919492350948147200 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 22 X false)).sum = (501277919492350948147200 : ℤ) := by decide +kernel
theorem trg76 : rows76.all targetCheck = true := by decide +kernel

def rows77 : List (List ℕ) := [[8,4,2,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1],[8,4,2,2,2,2,1,1],[8,4,2,2,2,2,2],[8,4,3,1,1,1,1,1,1,1],[8,4,3,2,1,1,1,1,1],[8,4,3,2,2,1,1,1],[8,4,3,2,2,2,1],[8,4,3,3,1,1,1,1],[8,4,3,3,2,1,1],[8,4,3,3,2,2],[8,4,3,3,3,1],[8,4,4,1,1,1,1,1,1],[8,4,4,2,1,1,1,1],[8,4,4,2,2,1,1]]
theorem src77 : rows77.all sourceCheck = true := by decide +kernel
theorem norm77 : (rows77.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 22 X true)).sum = (887336130095544729600000 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 22 X false)).sum = (887336130095544729600000 : ℤ) := by decide +kernel
theorem trg77 : rows77.all targetCheck = true := by decide +kernel

def rows78 : List (List ℕ) := [[8,4,4,2,2,2],[8,4,4,3,1,1,1],[8,4,4,3,2,1],[8,4,4,3,3],[8,4,4,4,1,1],[8,4,4,4,2],[8,5,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1],[8,5,2,2,1,1,1,1,1],[8,5,2,2,2,1,1,1],[8,5,2,2,2,2,1],[8,5,3,1,1,1,1,1,1],[8,5,3,2,1,1,1,1],[8,5,3,2,2,1,1],[8,5,3,2,2,2],[8,5,3,3,1,1,1]]
theorem src78 : rows78.all sourceCheck = true := by decide +kernel
theorem norm78 : (rows78.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 22 X true)).sum = (8048558862143402803200 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 22 X false)).sum = (8048558862143402803200 : ℤ) := by decide +kernel
theorem trg78 : rows78.all targetCheck = true := by decide +kernel

def rows79 : List (List ℕ) := [[8,5,3,3,2,1],[8,5,3,3,3],[8,5,4,1,1,1,1,1],[8,5,4,2,1,1,1],[8,5,4,2,2,1],[8,5,4,3,1,1],[8,5,4,3,2],[8,5,4,4,1],[8,5,5,1,1,1,1],[8,5,5,2,1,1],[8,5,5,2,2],[8,5,5,3,1],[8,5,5,4],[8,6,1,1,1,1,1,1,1,1],[8,6,2,1,1,1,1,1,1],[8,6,2,2,1,1,1,1]]
theorem src79 : rows79.all sourceCheck = true := by decide +kernel
theorem norm79 : (rows79.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 22 X true)).sum = (1868338987505890099200 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 22 X false)).sum = (1868338987505890099200 : ℤ) := by decide +kernel
theorem trg79 : rows79.all targetCheck = true := by decide +kernel

def rows80 : List (List ℕ) := [[8,6,2,2,2,1,1],[8,6,2,2,2,2],[8,6,3,1,1,1,1,1],[8,6,3,2,1,1,1],[8,6,3,2,2,1],[8,6,3,3,1,1],[8,6,3,3,2],[8,6,4,1,1,1,1],[8,6,4,2,1,1],[8,6,4,2,2],[8,6,4,3,1],[8,6,4,4],[8,6,5,1,1,1],[8,6,5,2,1],[8,6,5,3],[8,6,6,1,1]]
theorem src80 : rows80.all sourceCheck = true := by decide +kernel
theorem norm80 : (rows80.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 22 X true)).sum = (10116006549998469120000 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 22 X false)).sum = (10116006549998469120000 : ℤ) := by decide +kernel
theorem trg80 : rows80.all targetCheck = true := by decide +kernel

def rows81 : List (List ℕ) := [[8,6,6,2],[8,7,1,1,1,1,1,1,1],[8,7,2,1,1,1,1,1],[8,7,2,2,1,1,1],[8,7,2,2,2,1],[8,7,3,1,1,1,1],[8,7,3,2,1,1],[8,7,3,2,2],[8,7,3,3,1],[8,7,4,1,1,1],[8,7,4,2,1],[8,7,4,3],[8,7,5,1,1],[8,7,5,2],[8,7,6,1],[8,7,7]]
theorem src81 : rows81.all sourceCheck = true := by decide +kernel
theorem norm81 : (rows81.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 22 X true)).sum = (1261633469954457600000 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 22 X false)).sum = (1261633469954457600000 : ℤ) := by decide +kernel
theorem trg81 : rows81.all targetCheck = true := by decide +kernel

def rows82 : List (List ℕ) := [[8,8,1,1,1,1,1,1],[8,8,2,1,1,1,1],[8,8,2,2,1,1],[8,8,2,2,2],[8,8,3,1,1,1],[8,8,3,2,1],[8,8,3,3],[8,8,4,1,1],[8,8,4,2],[8,8,5,1],[8,8,6],[9,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1],[9,2,2,2,1,1,1,1,1,1,1],[9,2,2,2,2,1,1,1,1,1]]
theorem src82 : rows82.all sourceCheck = true := by decide +kernel
theorem norm82 : (rows82.map (sourceTerm 22 X)).sum = (13979341470302208000 : ℤ) := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 22 X true)).sum = (5498633810832896822280192000 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 22 X false)).sum = (5497354421501534764204032000 : ℤ) := by decide +kernel
theorem trg82 : rows82.all targetCheck = true := by decide +kernel

def rows83 : List (List ℕ) := [[9,2,2,2,2,2,1,1,1],[9,2,2,2,2,2,2,1],[9,3,1,1,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1],[9,3,2,2,2,1,1,1,1],[9,3,2,2,2,2,1,1],[9,3,2,2,2,2,2],[9,3,3,1,1,1,1,1,1,1],[9,3,3,2,1,1,1,1,1],[9,3,3,2,2,1,1,1],[9,3,3,2,2,2,1],[9,3,3,3,1,1,1,1],[9,3,3,3,2,1,1],[9,3,3,3,2,2],[9,3,3,3,3,1]]
theorem src83 : rows83.all sourceCheck = true := by decide +kernel
theorem norm83 : (rows83.map (sourceTerm 22 X)).sum = (42914522528317440000 : ℤ) := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 22 X true)).sum = (4552301779387720630272000 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 22 X false)).sum = (4577228589857677737984000 : ℤ) := by decide +kernel
theorem trg83 : rows83.all targetCheck = true := by decide +kernel

def rows84 : List (List ℕ) := [[9,4,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1],[9,4,2,2,1,1,1,1,1],[9,4,2,2,2,1,1,1],[9,4,2,2,2,2,1],[9,4,3,1,1,1,1,1,1],[9,4,3,2,1,1,1,1],[9,4,3,2,2,1,1],[9,4,3,2,2,2],[9,4,3,3,1,1,1],[9,4,3,3,2,1],[9,4,3,3,3],[9,4,4,1,1,1,1,1],[9,4,4,2,1,1,1],[9,4,4,2,2,1],[9,4,4,3,1,1]]
theorem src84 : rows84.all sourceCheck = true := by decide +kernel
theorem norm84 : (rows84.map (sourceTerm 22 X)).sum = (32709015887708160000 : ℤ) := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 22 X true)).sum = (18218128903613743104000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 22 X false)).sum = (10796155844002873344000 : ℤ) := by decide +kernel
theorem trg84 : rows84.all targetCheck = true := by decide +kernel

def rows85 : List (List ℕ) := [[9,4,4,3,2],[9,4,4,4,1],[9,5,1,1,1,1,1,1,1,1],[9,5,2,1,1,1,1,1,1],[9,5,2,2,1,1,1,1],[9,5,2,2,2,1,1],[9,5,2,2,2,2],[9,5,3,1,1,1,1,1],[9,5,3,2,1,1,1],[9,5,3,2,2,1],[9,5,3,3,1,1],[9,5,3,3,2],[9,5,4,1,1,1,1],[9,5,4,2,1,1],[9,5,4,2,2],[9,5,4,3,1]]
theorem src85 : rows85.all sourceCheck = true := by decide +kernel
theorem norm85 : (rows85.map (sourceTerm 22 X)).sum = (27356631469719552000 : ℤ) := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 22 X true)).sum = (5555775025872175104000 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 22 X false)).sum = (2977115155161219072000 : ℤ) := by decide +kernel
theorem trg85 : rows85.all targetCheck = true := by decide +kernel

def rows86 : List (List ℕ) := [[9,5,4,4],[9,5,5,1,1,1],[9,5,5,2,1],[9,5,5,3],[9,6,1,1,1,1,1,1,1],[9,6,2,1,1,1,1,1],[9,6,2,2,1,1,1],[9,6,2,2,2,1],[9,6,3,1,1,1,1],[9,6,3,2,1,1],[9,6,3,2,2],[9,6,3,3,1],[9,6,4,1,1,1],[9,6,4,2,1],[9,6,4,3],[9,6,5,1,1]]
theorem src86 : rows86.all sourceCheck = true := by decide +kernel
theorem norm86 : (rows86.map (sourceTerm 22 X)).sum = (33303725267484672000 : ℤ) := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 22 X true)).sum = (12058723857268408320000 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 22 X false)).sum = (13990339922782519296000 : ℤ) := by decide +kernel
theorem trg86 : rows86.all targetCheck = true := by decide +kernel

def rows87 : List (List ℕ) := [[9,6,5,2],[9,6,6,1],[9,7,1,1,1,1,1,1],[9,7,2,1,1,1,1],[9,7,2,2,1,1],[9,7,2,2,2],[9,7,3,1,1,1],[9,7,3,2,1],[9,7,3,3],[9,7,4,1,1],[9,7,4,2],[9,7,5,1],[9,7,6],[9,8,1,1,1,1,1],[9,8,2,1,1,1],[9,8,2,2,1]]
theorem src87 : rows87.all sourceCheck = true := by decide +kernel
theorem norm87 : (rows87.map (sourceTerm 22 X)).sum = (44008494103461888000 : ℤ) := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 22 X true)).sum = (3901690004253769728000 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 22 X false)).sum = (3111915947910561792000 : ℤ) := by decide +kernel
theorem trg87 : rows87.all targetCheck = true := by decide +kernel

def rows88 : List (List ℕ) := [[9,8,3,1,1],[9,8,3,2],[9,8,4,1],[9,8,5],[9,9,1,1,1,1],[9,9,2,1,1],[9,9,2,2],[9,9,3,1],[9,9,4],[10,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1,1,1,1],[10,2,2,1,1,1,1,1,1,1,1],[10,2,2,2,1,1,1,1,1,1],[10,2,2,2,2,1,1,1,1],[10,2,2,2,2,2,1,1],[10,2,2,2,2,2,2]]
theorem src88 : rows88.all sourceCheck = true := by decide +kernel
theorem norm88 : (rows88.map (sourceTerm 22 X)).sum = (27753104389570560000 : ℤ) := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 22 X true)).sum = (580438201865252290560000 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 22 X false)).sum = (580660226700368855040000 : ℤ) := by decide +kernel
theorem trg88 : rows88.all targetCheck = true := by decide +kernel

def rows89 : List (List ℕ) := [[10,3,1,1,1,1,1,1,1,1,1],[10,3,2,1,1,1,1,1,1,1],[10,3,2,2,1,1,1,1,1],[10,3,2,2,2,1,1,1],[10,3,2,2,2,2,1],[10,3,3,1,1,1,1,1,1],[10,3,3,2,1,1,1,1],[10,3,3,2,2,1,1],[10,3,3,2,2,2],[10,3,3,3,1,1,1],[10,3,3,3,2,1],[10,3,3,3,3],[10,4,1,1,1,1,1,1,1,1],[10,4,2,1,1,1,1,1,1],[10,4,2,2,1,1,1,1],[10,4,2,2,2,1,1]]
theorem src89 : rows89.all sourceCheck = true := by decide +kernel
theorem norm89 : (rows89.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 22 X true)).sum = (86172868758909284352000 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 22 X false)).sum = (86172868758909284352000 : ℤ) := by decide +kernel
theorem trg89 : rows89.all targetCheck = true := by decide +kernel


#print axioms trg89
end
end KiwiLean.S0047.FiniteAtlas22
