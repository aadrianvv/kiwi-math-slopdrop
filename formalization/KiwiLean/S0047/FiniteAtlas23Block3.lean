import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows20 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem norm20 : (rows20.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 23 X true)).sum = (1854837319041492065280 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 23 X false)).sum = (1854837319041492065280 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem norm21 : (rows21.map (sourceTerm 23 X)).sum = (105288301059874732800 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 23 X true)).sum = (296133530289792112083085920000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 23 X false)).sum = (296907540810058815840806803200 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[3,3,2,2,2,2,2,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,1,1,1],[3,3,2,2,2,2,2,2,2,2,1]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem norm22 : (rows22.map (sourceTerm 23 X)).sum = (17475918433512739200 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 23 X true)).sum = (2788001519014115515199088000 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 23 X false)).sum = (2916473007134808789440572800 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem norm23 : (rows23.map (sourceTerm 23 X)).sum = (284827908781785600 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 23 X true)).sum = (44326547240948071758489600 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 23 X false)).sum = (44312335467611495784192000 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[3,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,1,1,1,1],[3,3,3,2,2,2,2,2,2,1,1],[3,3,3,2,2,2,2,2,2,2],[3,3,3,3,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem norm24 : (rows24.map (sourceTerm 23 X)).sum = (61718056661470809600 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 23 X true)).sum = (905614228733211954615859200 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 23 X false)).sum = (903996011358470438343936000 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[3,3,3,3,2,2,2,1,1,1,1,1],[3,3,3,3,2,2,2,2,1,1,1],[3,3,3,3,2,2,2,2,2,1],[3,3,3,3,3,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1,1],[3,3,3,3,3,2,2,1,1,1,1],[3,3,3,3,3,2,2,2,1,1],[3,3,3,3,3,2,2,2,2],[3,3,3,3,3,3,1,1,1,1,1],[3,3,3,3,3,3,2,1,1,1],[3,3,3,3,3,3,2,2,1],[3,3,3,3,3,3,3,1,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem norm25 : (rows25.map (sourceTerm 23 X)).sum = (414623945712936960000 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 23 X true)).sum = (1174165259385551918284800000 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 23 X false)).sum = (1179173164342398779473920000 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[3,3,3,3,3,3,3,2]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem norm26 : (rows26.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 23 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 23 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem norm27 : (rows27.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 23 X true)).sum = (259131684277855509120 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 23 X false)).sum = (259131684277855509120 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem norm28 : (rows28.map (sourceTerm 23 X)).sum = (96984957858378670080 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 23 X true)).sum = (1035302240977765666260531728872320 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 23 X false)).sum = (1035329333829711279166200511198080 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem norm29 : (rows29.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 23 X true)).sum = (3013183224782903860047360 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 23 X false)).sum = (3013183224782903860047360 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem norm30 : (rows30.map (sourceTerm 23 X)).sum = (85981037814595123200 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 23 X true)).sum = (327690606917289954119221440000 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 23 X false)).sum = (351709502002469639031113510400 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[4,2,2,2,2,2,2,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1,1],[4,2,2,2,2,2,2,2,2,2,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem norm31 : (rows31.map (sourceTerm 23 X)).sum = (1047246048450201600 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 23 X true)).sum = (1221413283726626407264040793600 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 23 X false)).sum = (1221705833032908735019616908800 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem norm32 : (rows32.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 23 X true)).sum = (564928465466429064000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 23 X false)).sum = (564928465466429064000 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1,1],[4,3,2,2,2,2,2,2,2,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem norm33 : (rows33.map (sourceTerm 23 X)).sum = (117519529355336908800 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 23 X true)).sum = (643140654320910185686579132800 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 23 X false)).sum = (642039571543349466266744764800 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[4,3,2,2,2,2,2,2,2,2],[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1],[4,3,3,2,2,2,2,2,2,1],[4,3,3,3,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1,1],[4,3,3,3,2,2,2,2,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem norm34 : (rows34.map (sourceTerm 23 X)).sum = (229806390529812096000 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 23 X true)).sum = (1481820483575337395994504000 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 23 X false)).sum = (1489386185273050596572040000 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[4,3,3,3,2,2,2,2,2],[4,3,3,3,3,1,1,1,1,1,1,1],[4,3,3,3,3,2,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1],[4,3,3,3,3,2,2,2,1],[4,3,3,3,3,3,1,1,1,1],[4,3,3,3,3,3,2,1,1],[4,3,3,3,3,3,2,2],[4,3,3,3,3,3,3,1]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem norm35 : (rows35.map (sourceTerm 23 X)).sum = (261686839963925376000 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 23 X true)).sum = (1081530693408706789248000 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 23 X false)).sum = (744242662518566859648000 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem norm36 : (rows36.map (sourceTerm 23 X)).sum = (171682810016270192640 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 23 X true)).sum = (3019354298276751888325668956160 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 23 X false)).sum = (3019700756934289681834739558400 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[4,4,2,2,2,2,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1,1],[4,4,2,2,2,2,2,2,1,1,1],[4,4,2,2,2,2,2,2,2,1],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1,1],[4,4,3,2,2,2,2,2,1,1],[4,4,3,2,2,2,2,2,2],[4,4,3,3,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1],[4,4,3,3,2,2,2,2,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem norm37 : (rows37.map (sourceTerm 23 X)).sum = (81442971604644249600 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 23 X true)).sum = (1615000669081712361063014400 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 23 X false)).sum = (1639269898147506465237196800 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[4,4,3,3,3,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1],[4,4,3,3,3,2,2,1,1],[4,4,3,3,3,2,2,2],[4,4,3,3,3,3,1,1,1],[4,4,3,3,3,3,2,1],[4,4,3,3,3,3,3],[4,4,4,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1],[4,4,4,2,2,2,2,1,1,1],[4,4,4,2,2,2,2,2,1],[4,4,4,3,1,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1,1],[4,4,4,3,2,2,1,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem norm38 : (rows38.map (sourceTerm 23 X)).sum = (325608031594669824000 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 23 X true)).sum = (8961123849955792587072000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 23 X false)).sum = (10624085602894972143936000 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[4,4,4,3,2,2,2,1,1],[4,4,4,3,2,2,2,2],[4,4,4,3,3,1,1,1,1,1],[4,4,4,3,3,2,1,1,1],[4,4,4,3,3,2,2,1],[4,4,4,3,3,3,1,1],[4,4,4,3,3,3,2],[4,4,4,4,1,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1,1],[4,4,4,4,2,2,1,1,1],[4,4,4,4,2,2,2,1],[4,4,4,4,3,1,1,1,1],[4,4,4,4,3,2,1,1],[4,4,4,4,3,2,2],[4,4,4,4,3,3,1],[4,4,4,4,4,1,1,1]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem norm39 : (rows39.map (sourceTerm 23 X)).sum = (230821578025758720000 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 23 X true)).sum = (349588176168331324224000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 23 X false)).sum = (339893669891249457984000 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel


#print axioms trg39
end
end KiwiLean.S0047.FiniteAtlas23
