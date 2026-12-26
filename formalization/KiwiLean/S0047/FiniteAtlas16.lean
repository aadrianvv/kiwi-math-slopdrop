import KiwiLean.S0047.FiniteAtlas16Data
namespace KiwiLean.S0047.FiniteAtlas16
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 16 X true)).sum = (744027110585530433032644 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 16 X false)).sum = (744023906155004242212900 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 16 X true)).sum = (103508295901920 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 16 X false)).sum = (103508295901920 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 16 X true)).sum = (60301094676497897040 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 16 X false)).sum = (58188283340547906000 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 16 X true)).sum = (103611804197821920 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 16 X false)).sum = (103611804197821920 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1],[2,2,2,2,2,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 16 X true)).sum = (8079421648934595960 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 16 X false)).sum = (7362109158334290360 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1],[2,2,2,2,2,2,2,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 16 X true)).sum = (32968825842784431600 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 16 X false)).sum = (27845165195639391600 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,2,2]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 16 X true)).sum = (3562166675632464900 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 16 X false)).sum = (573364631464524900 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,1,1,1,1,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel

def rows9 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1],[3,2,2,2,2,1,1,1,1,1],[3,2,2,2,2,2,1,1,1],[3,2,2,2,2,2,2,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1],[3,3,2,1,1,1,1,1,1,1,1],[3,3,2,2,1,1,1,1,1,1],[3,3,2,2,2,1,1,1,1],[3,3,2,2,2,2,1,1],[3,3,2,2,2,2,2]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[3,3,3,1,1,1,1,1,1,1],[3,3,3,2,1,1,1,1,1],[3,3,3,2,2,1,1,1],[3,3,3,2,2,2,1],[3,3,3,3,1,1,1,1],[3,3,3,3,2,1,1],[3,3,3,3,2,2],[3,3,3,3,3,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[4,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 16 X true)).sum = (1137453801120 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 16 X false)).sum = (1137453801120 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1,1,1,1],[4,2,2,2,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1],[4,2,2,2,2,2,1,1],[4,2,2,2,2,2,2]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 16 X true)).sum = (1312657445070972000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 16 X false)).sum = (1393534960145808480 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1],[4,3,2,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1],[4,3,2,2,2,1,1,1],[4,3,2,2,2,2,1],[4,3,3,1,1,1,1,1,1],[4,3,3,2,1,1,1,1],[4,3,3,2,2,1,1],[4,3,3,2,2,2],[4,3,3,3,1,1,1],[4,3,3,3,2,1],[4,3,3,3,3]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1],[4,4,2,2,1,1,1,1],[4,4,2,2,2,1,1],[4,4,2,2,2,2],[4,4,3,1,1,1,1,1],[4,4,3,2,1,1,1],[4,4,3,2,2,1],[4,4,3,3,1,1],[4,4,3,3,2],[4,4,4,1,1,1,1],[4,4,4,2,1,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 16 X true)).sum = (7656368040921600 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 16 X false)).sum = (6777218563315200 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[4,4,4,2,2],[4,4,4,3,1],[4,4,4,4],[5,1,1,1,1,1,1,1,1,1,1,1],[5,2,1,1,1,1,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 16 X true)).sum = (174758736620115648 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 16 X false)).sum = (175679169853037760 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1],[5,2,2,2,2,1,1,1],[5,2,2,2,2,2,1],[5,3,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1],[5,3,2,2,1,1,1,1],[5,3,2,2,2,1,1],[5,3,2,2,2,2],[5,3,3,1,1,1,1,1],[5,3,3,2,1,1,1],[5,3,3,2,2,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 16 X true)).sum = (26082140646481920 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 16 X false)).sum = (36225195342336000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[5,3,3,3,1,1],[5,3,3,3,2],[5,4,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1],[5,4,2,2,1,1,1],[5,4,2,2,2,1],[5,4,3,1,1,1,1],[5,4,3,2,1,1],[5,4,3,2,2],[5,4,3,3,1],[5,4,4,1,1,1],[5,4,4,2,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 16 X true)).sum = (645886523842560 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 16 X false)).sum = (1063923865804800 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[5,4,4,3],[5,5,1,1,1,1,1,1],[5,5,2,1,1,1,1],[5,5,2,2,1,1],[5,5,2,2,2],[5,5,3,1,1,1],[5,5,3,2,1],[5,5,3,3],[5,5,4,1,1],[5,5,4,2],[5,5,5,1],[6,1,1,1,1,1,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 16 X true)).sum = (1195444523040768 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 16 X false)).sum = (989229505904640 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel

def rows20 : List (List ℕ) := [[6,2,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1],[6,2,2,2,1,1,1,1],[6,2,2,2,2,1,1],[6,2,2,2,2,2],[6,3,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1],[6,3,2,2,1,1,1],[6,3,2,2,2,1],[6,3,3,1,1,1,1],[6,3,3,2,1,1],[6,3,3,2,2]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[6,3,3,3,1],[6,4,1,1,1,1,1,1],[6,4,2,1,1,1,1],[6,4,2,2,1,1],[6,4,2,2,2],[6,4,3,1,1,1],[6,4,3,2,1],[6,4,3,3],[6,4,4,1,1],[6,4,4,2],[6,5,1,1,1,1,1],[6,5,2,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[6,5,2,2,1],[6,5,3,1,1],[6,5,3,2],[6,5,4,1],[6,5,5],[6,6,1,1,1,1],[6,6,2,1,1],[6,6,2,2],[6,6,3,1],[6,6,4],[7,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[7,2,2,1,1,1,1,1],[7,2,2,2,1,1,1],[7,2,2,2,2,1],[7,3,1,1,1,1,1,1],[7,3,2,1,1,1,1],[7,3,2,2,1,1],[7,3,2,2,2],[7,3,3,1,1,1],[7,3,3,2,1],[7,3,3,3],[7,4,1,1,1,1,1],[7,4,2,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[7,4,2,2,1],[7,4,3,1,1],[7,4,3,2],[7,4,4,1],[7,5,1,1,1,1],[7,5,2,1,1],[7,5,2,2],[7,5,3,1],[7,5,4],[7,6,1,1,1],[7,6,2,1],[7,6,3]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[7,7,1,1],[7,7,2],[8,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1],[8,2,2,1,1,1,1],[8,2,2,2,1,1],[8,2,2,2,2],[8,3,1,1,1,1,1],[8,3,2,1,1,1],[8,3,2,2,1],[8,3,3,1,1],[8,3,3,2]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 16 X true)).sum = (617287685414400 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 16 X false)).sum = (1408169143180800 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[8,4,1,1,1,1],[8,4,2,1,1],[8,4,2,2],[8,4,3,1],[8,4,4],[8,5,1,1,1],[8,5,2,1],[8,5,3],[8,6,1,1],[8,6,2],[8,7,1]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 16 X true)).sum = (61395311577600 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 16 X false)).sum = (117886844275200 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[8,8],[9,1,1,1,1,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 16 X true)).sum = (653837184000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 16 X false)).sum = (16345929600000 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[9,2,1,1,1,1,1],[9,2,2,1,1,1],[9,2,2,2,1],[9,3,1,1,1,1],[9,3,2,1,1],[9,3,2,2],[9,3,3,1],[9,4,1,1,1],[9,4,2,1],[9,4,3],[9,5,1,1],[9,5,2]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[9,6,1],[9,7],[10,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 16 X true)).sum = (3766102179840 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 16 X false)).sum = (3766102179840 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[10,2,1,1,1,1],[10,2,2,1,1],[10,2,2,2],[10,3,1,1,1],[10,3,2,1],[10,3,3],[10,4,1,1],[10,4,2]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 16 X true)).sum = (290826779443200 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 16 X false)).sum = (290826779443200 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[10,5,1],[10,6]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 16 X true)).sum = (15064408719360 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 16 X false)).sum = (15064408719360 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[11,1,1,1,1,1],[11,2,1,1,1],[11,2,2,1]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 16 X true)).sum = (20922789888000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 16 X false)).sum = (57442568601600 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[11,3,1,1],[11,3,2],[11,4,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 16 X true)).sum = (1902071808000 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 16 X false)).sum = (1902071808000 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[11,5],[12,1,1,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 16 X false)).sum = (1521657446400 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[12,2,1,1],[12,2,2]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[12,3,1]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[12,4]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[13,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[13,2,1]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel

def rows40 : List (List ℕ) := [[13,3]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[14,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 16 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 16 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by decide +kernel

def rows42 : List (List ℕ) := [[14,2],[15,1],[16]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 16 X true)).sum = (5230697472000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 16 X false)).sum = (5230697472000 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

theorem cover : quickPartitionRows 16 16 = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 := by decide +kernel

theorem source_all : (quickPartitionRows 16 16).all sourceCheck = true := by
  rw [cover]
  simp only [List.all_append,src0,src1,src2,src3,src4,src5,src6,src7,src8,src9,src10,src11,src12,src13,src14,src15,src16,src17,src18,src19,src20,src21,src22,src23,src24,src25,src26,src27,src28,src29,src30,src31,src32,src33,src34,src35,src36,src37,src38,src39,src40,src41,src42,Bool.and_true]

theorem target_all : (quickPartitionRows 16 16).all targetCheck = true := by
  rw [cover]
  simp only [List.all_append,trg0,trg1,trg2,trg3,trg4,trg5,trg6,trg7,trg8,trg9,trg10,trg11,trg12,trg13,trg14,trg15,trg16,trg17,trg18,trg19,trg20,trg21,trg22,trg23,trg24,trg25,trg26,trg27,trg28,trg29,trg30,trg31,trg32,trg33,trg34,trg35,trg36,trg37,trg38,trg39,trg40,trg41,trg42,Bool.and_true]

theorem energy_all (p : Bool) : energy (quickClassCatalogue 16) (classSize 16) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,neg36,neg37,neg38,neg39,neg40,neg41,neg42,U]
    decide +kernel
  · simp only [List.map_append,List.sum_append,pos0,pos1,pos2,pos3,pos4,pos5,pos6,pos7,pos8,pos9,pos10,pos11,pos12,pos13,pos14,pos15,pos16,pos17,pos18,pos19,pos20,pos21,pos22,pos23,pos24,pos25,pos26,pos27,pos28,pos29,pos30,pos31,pos32,pos33,pos34,pos35,pos36,pos37,pos38,pos39,pos40,pos41,pos42,U]
    decide +kernel

theorem degree_16_optimal (a : Tableau 16 (finiteSource 6)) : OptimalSplitSource a := by
  apply short_row_prefix_certificate a (by decide) (finiteSource_self_conjugate 6)
    (N:=16) (by decide) (compactChar 6) (compactChar_correct 6) X U
    order limit _ energy_all order_valid target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [source_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)

#print axioms degree_16_optimal
end
end KiwiLean.S0047.FiniteAtlas16
