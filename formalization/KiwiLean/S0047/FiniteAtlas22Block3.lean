import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows20 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem norm20 : (rows20.map (sourceTerm 22 X)).sum = (6399506459394048000 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 22 X true)).sum = (13722052075132077537616723968000 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 22 X false)).sum = (13722014591430883058047254528000 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem norm21 : (rows21.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 22 X true)).sum = (767940775127285760000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 22 X false)).sum = (767940775127285760000 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem norm22 : (rows22.map (sourceTerm 22 X)).sum = (2067532856111923200 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 22 X true)).sum = (269182514632674661053235200 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 22 X false)).sum = (257072395785227415532339200 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[3,3,2,2,2,2,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,1,1,1,1],[3,3,2,2,2,2,2,2,2,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem norm23 : (rows23.map (sourceTerm 22 X)).sum = (4229044478410752000 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 22 X true)).sum = (298743744921456881958912000 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 22 X false)).sum = (273973047278951152484352000 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[3,3,2,2,2,2,2,2,2,2],[3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem norm24 : (rows24.map (sourceTerm 22 X)).sum = (1996304375012147200 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 22 X true)).sum = (3589500828505630214124748800 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 22 X false)).sum = (3589838826791972270791475200 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[3,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,1,1,1,1,1],[3,3,3,2,2,2,2,2,1,1,1],[3,3,3,2,2,2,2,2,2,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem norm25 : (rows25.map (sourceTerm 22 X)).sum = (5537007417317376000 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 22 X true)).sum = (4791345925150348685721600 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 22 X false)).sum = (5728827724991188251033600 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[3,3,3,3,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1],[3,3,3,3,2,2,2,1,1,1,1],[3,3,3,3,2,2,2,2,1,1],[3,3,3,3,2,2,2,2,2],[3,3,3,3,3,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem norm26 : (rows26.map (sourceTerm 22 X)).sum = (7141570442303897600 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 22 X true)).sum = (1362942894984537400934400 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 22 X false)).sum = (1337371330136548612505600 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[3,3,3,3,3,2,2,1,1,1],[3,3,3,3,3,2,2,2,1],[3,3,3,3,3,3,1,1,1,1],[3,3,3,3,3,3,2,1,1],[3,3,3,3,3,3,2,2],[3,3,3,3,3,3,3,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem norm27 : (rows27.map (sourceTerm 22 X)).sum = (5567752423833600000 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 22 X true)).sum = (55879676480185958400000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 22 X false)).sum = (56701990684321382400000 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem norm28 : (rows28.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 22 X true)).sum = (224776053325824000 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 22 X false)).sum = (224776053325824000 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem norm29 : (rows29.map (sourceTerm 22 X)).sum = (1903985392877568000 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 22 X true)).sum = (539855021556463487614451712000 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 22 X false)).sum = (539837786376049497008504832000 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem norm30 : (rows30.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 22 X true)).sum = (2063444169531064320000 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 22 X false)).sum = (2063444169531064320000 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem norm31 : (rows31.map (sourceTerm 22 X)).sum = (6202598568335769600 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 22 X true)).sum = (3186349248789849250883174400 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 22 X false)).sum = (3130202334133502930740838400 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[4,2,2,2,2,2,2,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1],[4,2,2,2,2,2,2,2,2,2]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem norm32 : (rows32.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 22 X true)).sum = (213780038018011622277120000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 22 X false)).sum = (213780038018011622277120000 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem norm33 : (rows33.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 22 X true)).sum = (447486150279168000 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 22 X false)).sum = (447486150279168000 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1],[4,3,2,2,2,2,2,2,2,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem norm34 : (rows34.map (sourceTerm 22 X)).sum = (4434089059182182400 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 22 X true)).sum = (2220491665790395759912550400 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 22 X false)).sum = (2219089784193444721124966400 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1],[4,3,3,2,2,2,2,2,1,1],[4,3,3,2,2,2,2,2,2],[4,3,3,3,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1],[4,3,3,3,2,2,2,2,1]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem norm35 : (rows35.map (sourceTerm 22 X)).sum = (8202584186250854400 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 22 X true)).sum = (895276384058594240102400 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 22 X false)).sum = (558496990892951126016000 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[4,3,3,3,3,1,1,1,1,1,1],[4,3,3,3,3,2,1,1,1,1],[4,3,3,3,3,2,2,1,1],[4,3,3,3,3,2,2,2],[4,3,3,3,3,3,1,1,1],[4,3,3,3,3,3,2,1],[4,3,3,3,3,3,3]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem norm36 : (rows36.map (sourceTerm 22 X)).sum = (13876552194785280000 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 22 X true)).sum = (19875882523422621696000 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 22 X false)).sum = (17951667285745729536000 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem norm37 : (rows37.map (sourceTerm 22 X)).sum = (17201775722574643200 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 22 X true)).sum = (83119510610159695491288268800 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 22 X false)).sum = (83124090410928073764293836800 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[4,4,2,2,2,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1],[4,4,2,2,2,2,2,2,1,1],[4,4,2,2,2,2,2,2,2],[4,4,3,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1],[4,4,3,2,2,2,2,2,1],[4,4,3,3,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1],[4,4,3,3,2,2,2,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem norm38 : (rows38.map (sourceTerm 22 X)).sum = (14208147727751577600 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 22 X true)).sum = (47978931627763067938406400 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 22 X false)).sum = (48728212506333775134720000 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[4,4,3,3,2,2,2,2],[4,4,3,3,3,1,1,1,1,1],[4,4,3,3,3,2,1,1,1],[4,4,3,3,3,2,2,1],[4,4,3,3,3,3,1,1],[4,4,3,3,3,3,2],[4,4,4,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1],[4,4,4,2,2,2,2,1,1],[4,4,4,2,2,2,2,2],[4,4,4,3,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1],[4,4,4,3,2,2,1,1,1],[4,4,4,3,2,2,2,1]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem norm39 : (rows39.map (sourceTerm 22 X)).sum = (24977793950613504000 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 22 X true)).sum = (1913571889104081862656000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 22 X false)).sum = (1909575442071983702016000 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel


#print axioms trg39
end
end KiwiLean.S0047.FiniteAtlas22
