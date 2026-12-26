import KiwiLean.S0047.FiniteAtlas20Data
namespace KiwiLean.S0047.FiniteAtlas20
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 20 X true)).sum = (276333137594727983721816515481600 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 20 X false)).sum = (276333129021690700593673894170624 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 20 X true)).sum = (3158421458961162240 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 20 X false)).sum = (3158421458961162240 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 20 X true)).sum = (21974499360625166155860111360 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 20 X false)).sum = (21965283419273334217197711360 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 20 X true)).sum = (9664769664421156454400 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 20 X false)).sum = (9664769664421156454400 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 20 X true)).sum = (58110137233148820634214400 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 20 X false)).sum = (44691726624881517941760000 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 20 X true)).sum = (2902330330225673283256320 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 20 X false)).sum = (2902330330225673283256320 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 20 X true)).sum = (37433149993913770736640000 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 20 X false)).sum = (10322483662924730602905600 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 20 X true)).sum = (87069909906770198497689600 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 20 X false)).sum = (87069909906770198497689600 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 20 X true)).sum = (167862583476033526080000000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 20 X false)).sum = (158713667152214910607872000 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 20 X true)).sum = (108837387383462748122112000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 20 X false)).sum = (108837387383462748122112000 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 20 X true)).sum = (13801452525714378721996800 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 20 X false)).sum = (8312102731423209438720000 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 20 X true)).sum = (3730346475994644774186885120 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 20 X false)).sum = (3730333282647025309516800000 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 20 X true)).sum = (396625409435566080 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 20 X false)).sum = (396625409435566080 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 20 X true)).sum = (3955133832955174608076800 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 20 X false)).sum = (3918916800274291200000000 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 20 X true)).sum = (541393683879547699200 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 20 X false)).sum = (541393683879547699200 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 20 X true)).sum = (8576088190519449600000 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 20 X false)).sum = (6392315347980097536000 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 20 X true)).sum = (269715397105165352140800 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 20 X false)).sum = (214684321473173680128000 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[3,2,2,2,2,2,2,2,1,1,1],[3,2,2,2,2,2,2,2,2,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 20 X true)).sum = (464761847518886421504000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 20 X false)).sum = (304254543592244044800000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 20 X true)).sum = (9610015578542688301977600 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 20 X false)).sum = (9609245205736188418560000 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 20 X true)).sum = (351250227430502400 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 20 X false)).sum = (351250227430502400 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel

def rows20 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,1,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 20 X true)).sum = (217272051627363532800 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 20 X false)).sum = (173917737841655808000 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[3,3,2,2,2,2,1,1,1,1,1,1],[3,3,2,2,2,2,2,1,1,1,1],[3,3,2,2,2,2,2,2,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 20 X true)).sum = (9583725604703298048000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 20 X false)).sum = (7560524294703604224000 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[3,3,2,2,2,2,2,2,2]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 20 X true)).sum = (521606587734296064000 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 20 X false)).sum = (521606587734296064000 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[3,3,3,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,1,1,1,1,1,1,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 20 X true)).sum = (60736564496298442752000 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 20 X false)).sum = (60668436288920902041600 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[3,3,3,2,2,1,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1,1],[3,3,3,2,2,2,2,1,1,1],[3,3,3,2,2,2,2,2,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 20 X true)).sum = (245549324110970880000 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 20 X false)).sum = (118239037597384704000 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[3,3,3,3,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1],[3,3,3,3,2,2,2,1,1],[3,3,3,3,2,2,2,2]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 20 X true)).sum = (2686061391842949120000 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 20 X false)).sum = (2639141138828113920000 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[3,3,3,3,3,1,1,1,1,1],[3,3,3,3,3,2,1,1,1],[3,3,3,3,3,2,2,1],[3,3,3,3,3,3,1,1],[3,3,3,3,3,3,2]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 20 X true)).sum = (35739746380800000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 20 X false)).sum = (35739746380800000 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 20 X true)).sum = (297401544906196855490150400 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 20 X false)).sum = (297544417887594364733030400 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 20 X true)).sum = (195139015239168000000 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 20 X false)).sum = (195139015239168000000 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[4,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 20 X true)).sum = (48755266168559324774400 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 20 X false)).sum = (60316416511414718054400 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[4,2,2,2,2,2,1,1,1,1,1,1],[4,2,2,2,2,2,2,1,1,1,1],[4,2,2,2,2,2,2,2,1,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 20 X true)).sum = (1374193551414809309184000 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 20 X false)).sum = (1703900431562907561984000 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[4,2,2,2,2,2,2,2,2]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 20 X true)).sum = (72445359407541120000000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 20 X false)).sum = (72445359407541120000000 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 20 X true)).sum = (16011406378598400 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 20 X false)).sum = (16011406378598400 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 20 X true)).sum = (5841921374826253516800 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 20 X false)).sum = (9244610562155544576000 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[4,3,2,2,2,2,2,2,1],[4,3,3,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1],[4,3,3,2,2,2,2,1,1],[4,3,3,2,2,2,2,2],[4,3,3,3,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 20 X true)).sum = (3629813719739926118400 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 20 X false)).sum = (3590145831758988902400 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[4,3,3,3,2,2,1,1,1],[4,3,3,3,2,2,2,1],[4,3,3,3,3,1,1,1,1],[4,3,3,3,3,2,1,1],[4,3,3,3,3,2,2],[4,3,3,3,3,3,1],[4,4,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 20 X true)).sum = (123753720135988931788800 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 20 X false)).sum = (122970325689356053708800 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[4,4,2,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1],[4,4,2,2,2,2,2,1,1],[4,4,2,2,2,2,2,2],[4,4,3,1,1,1,1,1,1,1,1,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 20 X true)).sum = (50260549657814957260800 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 20 X false)).sum = (41216641926086327500800 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[4,4,3,2,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1],[4,4,3,2,2,2,1,1,1],[4,4,3,2,2,2,2,1],[4,4,3,3,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1],[4,4,3,3,2,2,1,1],[4,4,3,3,2,2,2],[4,4,3,3,3,1,1,1],[4,4,3,3,3,2,1],[4,4,3,3,3,3],[4,4,4,1,1,1,1,1,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 20 X true)).sum = (51089494015752192000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 20 X false)).sum = (20434928712726528000 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[4,4,4,2,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1],[4,4,4,2,2,2,1,1],[4,4,4,2,2,2,2],[4,4,4,3,1,1,1,1,1],[4,4,4,3,2,1,1,1],[4,4,4,3,2,2,1],[4,4,4,3,3,1,1],[4,4,4,3,3,2],[4,4,4,4,1,1,1,1],[4,4,4,4,2,1,1],[4,4,4,4,2,2]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 20 X true)).sum = (5150940131711582208000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 20 X false)).sum = (5150940131711582208000 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel

def rows40 : List (List ℕ) := [[4,4,4,4,3,1],[4,4,4,4,4]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 20 X true)).sum = (381479034882097152000 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 20 X false)).sum = (381479034882097152000 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 20 X true)).sum = (813209228924264244417945600 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 20 X false)).sum = (813224273449205402141220864 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by decide +kernel

def rows42 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 20 X true)).sum = (1826501182638612480 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 20 X false)).sum = (1826501182638612480 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 20 X true)).sum = (2863918389095877603409920 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 20 X false)).sum = (2921322711978805424209920 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[5,2,2,2,2,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1],[5,2,2,2,2,2,2,1,1,1],[5,2,2,2,2,2,2,2,1]]
theorem src44 : rows44.all sourceCheck = true := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 20 X true)).sum = (177659107726116595138560 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 20 X false)).sum = (179663040452211529973760 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by decide +kernel

def rows45 : List (List ℕ) := [[5,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1]]
theorem src45 : rows45.all sourceCheck = true := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 20 X true)).sum = (54667383717470069145600 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 20 X false)).sum = (54779279136859848130560 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by decide +kernel

def rows46 : List (List ℕ) := [[5,3,2,2,2,2,1,1,1,1],[5,3,2,2,2,2,2,1,1],[5,3,2,2,2,2,2,2],[5,3,3,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1],[5,3,3,2,2,2,1,1,1],[5,3,3,2,2,2,2,1],[5,3,3,3,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1],[5,3,3,3,2,2,1,1],[5,3,3,3,2,2,2]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 20 X true)).sum = (1408830123704164761600 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 20 X false)).sum = (1518665222650447872000 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[5,3,3,3,3,1,1,1],[5,3,3,3,3,2,1],[5,3,3,3,3,3],[5,4,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1],[5,4,2,2,2,2,1,1,1],[5,4,2,2,2,2,2,1],[5,4,3,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 20 X true)).sum = (4665385265853312000000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 20 X false)).sum = (4847533163631199641600 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by decide +kernel

def rows48 : List (List ℕ) := [[5,4,3,2,2,2,1,1],[5,4,3,2,2,2,2],[5,4,3,3,1,1,1,1,1],[5,4,3,3,2,1,1,1],[5,4,3,3,2,2,1],[5,4,3,3,3,1,1],[5,4,3,3,3,2],[5,4,4,1,1,1,1,1,1,1],[5,4,4,2,1,1,1,1,1],[5,4,4,2,2,1,1,1],[5,4,4,2,2,2,1],[5,4,4,3,1,1,1,1]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 20 X true)).sum = (23809856171092992000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 20 X false)).sum = (14147759624334336000 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[5,4,4,3,2,1,1],[5,4,4,3,2,2],[5,4,4,3,3,1],[5,4,4,4,1,1,1],[5,4,4,4,2,1],[5,4,4,4,3],[5,5,1,1,1,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1],[5,5,2,2,2,2,1,1],[5,5,2,2,2,2,2]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 20 X true)).sum = (113567724266502905118720 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 20 X false)).sum = (113274549101453737181184 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[5,5,3,1,1,1,1,1,1,1],[5,5,3,2,1,1,1,1,1],[5,5,3,2,2,1,1,1],[5,5,3,2,2,2,1],[5,5,3,3,1,1,1,1],[5,5,3,3,2,1,1],[5,5,3,3,2,2],[5,5,3,3,3,1],[5,5,4,1,1,1,1,1,1],[5,5,4,2,1,1,1,1],[5,5,4,2,2,1,1],[5,5,4,2,2,2]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 20 X true)).sum = (28870823338618060800 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 20 X false)).sum = (33395557663920291840 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[5,5,4,3,1,1,1],[5,5,4,3,2,1],[5,5,4,3,3],[5,5,4,4,1,1],[5,5,4,4,2],[5,5,5,1,1,1,1,1],[5,5,5,2,1,1,1],[5,5,5,2,2,1],[5,5,5,3,1,1],[5,5,5,3,2],[5,5,5,4,1],[5,5,5,5]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 20 X true)).sum = (11394091071627264000 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 20 X false)).sum = (9766966208558727168 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel

def rows52 : List (List ℕ) := [[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1],[6,2,2,2,2,2,2,1,1],[6,2,2,2,2,2,2,2],[6,3,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 20 X true)).sum = (1130037445021549200998400 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 20 X false)).sum = (1116723541707071623987200 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[6,3,2,2,2,2,1,1,1],[6,3,2,2,2,2,2,1],[6,3,3,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1],[6,3,3,2,2,2,1,1],[6,3,3,2,2,2,2],[6,3,3,3,1,1,1,1,1],[6,3,3,3,2,1,1,1],[6,3,3,3,2,2,1],[6,3,3,3,3,1,1],[6,3,3,3,3,2]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 20 X true)).sum = (1353571099056304128000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 20 X false)).sum = (1281313909413457920000 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[6,4,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1],[6,4,2,2,2,2,1,1],[6,4,2,2,2,2,2],[6,4,3,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1],[6,4,3,2,2,1,1,1],[6,4,3,2,2,2,1],[6,4,3,3,1,1,1,1],[6,4,3,3,2,1,1]]
theorem src54 : rows54.all sourceCheck = true := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 20 X true)).sum = (1197635596454449152000 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 20 X false)).sum = (1158931601078656204800 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by decide +kernel

def rows55 : List (List ℕ) := [[6,4,3,3,2,2],[6,4,3,3,3,1],[6,4,4,1,1,1,1,1,1],[6,4,4,2,1,1,1,1],[6,4,4,2,2,1,1],[6,4,4,2,2,2],[6,4,4,3,1,1,1],[6,4,4,3,2,1],[6,4,4,3,3],[6,4,4,4,1,1],[6,4,4,4,2],[6,5,1,1,1,1,1,1,1,1,1]]
theorem src55 : rows55.all sourceCheck = true := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 20 X true)).sum = (23041416348311961600 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 20 X false)).sum = (18175612331958681600 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by decide +kernel

def rows56 : List (List ℕ) := [[6,5,2,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1],[6,5,2,2,2,1,1,1],[6,5,2,2,2,2,1],[6,5,3,1,1,1,1,1,1],[6,5,3,2,1,1,1,1],[6,5,3,2,2,1,1],[6,5,3,2,2,2],[6,5,3,3,1,1,1],[6,5,3,3,2,1],[6,5,3,3,3],[6,5,4,1,1,1,1,1]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 20 X true)).sum = (56270802943324569600 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 20 X false)).sum = (100007429901745766400 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[6,5,4,2,1,1,1],[6,5,4,2,2,1],[6,5,4,3,1,1],[6,5,4,3,2],[6,5,4,4,1],[6,5,5,1,1,1,1],[6,5,5,2,1,1],[6,5,5,2,2],[6,5,5,3,1],[6,5,5,4],[6,6,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1]]
theorem src57 : rows57.all sourceCheck = true := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 20 X true)).sum = (923016786143458406400 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 20 X false)).sum = (863652818619182592000 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by decide +kernel

def rows58 : List (List ℕ) := [[6,6,2,2,1,1,1,1],[6,6,2,2,2,1,1],[6,6,2,2,2,2],[6,6,3,1,1,1,1,1],[6,6,3,2,1,1,1],[6,6,3,2,2,1],[6,6,3,3,1,1],[6,6,3,3,2],[6,6,4,1,1,1,1],[6,6,4,2,1,1],[6,6,4,2,2],[6,6,4,3,1]]
theorem src58 : rows58.all sourceCheck = true := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 20 X true)).sum = (228815278626654720000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 20 X false)).sum = (151570639867046400000 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by decide +kernel

def rows59 : List (List ℕ) := [[6,6,4,4],[6,6,5,1,1,1],[6,6,5,2,1],[6,6,5,3],[6,6,6,1,1],[6,6,6,2],[7,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1],[7,2,2,2,2,2,1,1,1]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 20 X true)).sum = (59778373442064076800 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 20 X false)).sum = (87365194871018803200 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[7,2,2,2,2,2,2,1],[7,3,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1],[7,3,2,2,2,2,1,1],[7,3,2,2,2,2,2],[7,3,3,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1],[7,3,3,2,2,1,1,1],[7,3,3,2,2,2,1],[7,3,3,3,1,1,1,1]]
theorem src60 : rows60.all sourceCheck = true := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 20 X true)).sum = (45437526356763340800 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 20 X false)).sum = (67327079456680243200 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by decide +kernel

def rows61 : List (List ℕ) := [[7,3,3,3,2,1,1],[7,3,3,3,2,2],[7,3,3,3,3,1],[7,4,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1],[7,4,2,2,2,1,1,1],[7,4,2,2,2,2,1],[7,4,3,1,1,1,1,1,1],[7,4,3,2,1,1,1,1],[7,4,3,2,2,1,1],[7,4,3,2,2,2]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 20 X true)).sum = (12478920789823488000 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 20 X false)).sum = (8972452498673664000 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel

def rows62 : List (List ℕ) := [[7,4,3,3,1,1,1],[7,4,3,3,2,1],[7,4,3,3,3],[7,4,4,1,1,1,1,1],[7,4,4,2,1,1,1],[7,4,4,2,2,1],[7,4,4,3,1,1],[7,4,4,3,2],[7,4,4,4,1],[7,5,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1],[7,5,2,2,1,1,1,1]]
theorem src62 : rows62.all sourceCheck = true := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 20 X true)).sum = (3248165540242022400 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 20 X false)).sum = (7657896973792665600 : ℤ) := by decide +kernel
theorem trg62 : rows62.all targetCheck = true := by decide +kernel

def rows63 : List (List ℕ) := [[7,5,2,2,2,1,1],[7,5,2,2,2,2],[7,5,3,1,1,1,1,1],[7,5,3,2,1,1,1],[7,5,3,2,2,1],[7,5,3,3,1,1],[7,5,3,3,2],[7,5,4,1,1,1,1],[7,5,4,2,1,1],[7,5,4,2,2],[7,5,4,3,1],[7,5,4,4]]
theorem src63 : rows63.all sourceCheck = true := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 20 X true)).sum = (1289775967390310400 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 20 X false)).sum = (2135112871501209600 : ℤ) := by decide +kernel
theorem trg63 : rows63.all targetCheck = true := by decide +kernel

def rows64 : List (List ℕ) := [[7,5,5,1,1,1],[7,5,5,2,1],[7,5,5,3],[7,6,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1],[7,6,2,2,1,1,1],[7,6,2,2,2,1],[7,6,3,1,1,1,1],[7,6,3,2,1,1],[7,6,3,2,2],[7,6,3,3,1],[7,6,4,1,1,1]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 20 X true)).sum = (5038424206457241600 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 20 X false)).sum = (6465726717920870400 : ℤ) := by decide +kernel
theorem trg64 : rows64.all targetCheck = true := by decide +kernel

def rows65 : List (List ℕ) := [[7,6,4,2,1],[7,6,4,3],[7,6,5,1,1],[7,6,5,2],[7,6,6,1],[7,7,1,1,1,1,1,1],[7,7,2,1,1,1,1],[7,7,2,2,1,1],[7,7,2,2,2],[7,7,3,1,1,1],[7,7,3,2,1],[7,7,3,3]]
theorem src65 : rows65.all sourceCheck = true := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 20 X true)).sum = (345626555129856000 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 20 X false)).sum = (1457810330296320000 : ℤ) := by decide +kernel
theorem trg65 : rows65.all targetCheck = true := by decide +kernel

def rows66 : List (List ℕ) := [[7,7,4,1,1],[7,7,4,2],[7,7,5,1],[7,7,6],[8,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1],[8,2,2,2,2,2,1,1],[8,2,2,2,2,2,2],[8,3,1,1,1,1,1,1,1,1,1]]
theorem src66 : rows66.all sourceCheck = true := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 20 X true)).sum = (2480677638643556352000 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 20 X false)).sum = (2480677638643556352000 : ℤ) := by decide +kernel
theorem trg66 : rows66.all targetCheck = true := by decide +kernel

def rows67 : List (List ℕ) := [[8,3,2,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1],[8,3,2,2,2,1,1,1],[8,3,2,2,2,2,1],[8,3,3,1,1,1,1,1,1],[8,3,3,2,1,1,1,1],[8,3,3,2,2,1,1],[8,3,3,2,2,2],[8,3,3,3,1,1,1],[8,3,3,3,2,1],[8,3,3,3,3],[8,4,1,1,1,1,1,1,1,1]]
theorem src67 : rows67.all sourceCheck = true := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 20 X true)).sum = (83828921178562560000 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 20 X false)).sum = (83828921178562560000 : ℤ) := by decide +kernel
theorem trg67 : rows67.all targetCheck = true := by decide +kernel

def rows68 : List (List ℕ) := [[8,4,2,1,1,1,1,1,1],[8,4,2,2,1,1,1,1],[8,4,2,2,2,1,1],[8,4,2,2,2,2],[8,4,3,1,1,1,1,1],[8,4,3,2,1,1,1],[8,4,3,2,2,1],[8,4,3,3,1,1],[8,4,3,3,2],[8,4,4,1,1,1,1],[8,4,4,2,1,1],[8,4,4,2,2]]
theorem src68 : rows68.all sourceCheck = true := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 20 X true)).sum = (7204093168656384000 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 20 X false)).sum = (7204093168656384000 : ℤ) := by decide +kernel
theorem trg68 : rows68.all targetCheck = true := by decide +kernel

def rows69 : List (List ℕ) := [[8,4,4,3,1],[8,4,4,4],[8,5,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1],[8,5,2,2,1,1,1],[8,5,2,2,2,1],[8,5,3,1,1,1,1],[8,5,3,2,1,1],[8,5,3,2,2],[8,5,3,3,1],[8,5,4,1,1,1],[8,5,4,2,1]]
theorem src69 : rows69.all sourceCheck = true := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 20 X true)).sum = (26402779412545536000 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 20 X false)).sum = (26402779412545536000 : ℤ) := by decide +kernel
theorem trg69 : rows69.all targetCheck = true := by decide +kernel

def rows70 : List (List ℕ) := [[8,5,4,3],[8,5,5,1,1],[8,5,5,2],[8,6,1,1,1,1,1,1],[8,6,2,1,1,1,1],[8,6,2,2,1,1],[8,6,2,2,2],[8,6,3,1,1,1],[8,6,3,2,1],[8,6,3,3],[8,6,4,1,1],[8,6,4,2]]
theorem src70 : rows70.all sourceCheck = true := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 20 X true)).sum = (6001158286835712000 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 20 X false)).sum = (6001158286835712000 : ℤ) := by decide +kernel
theorem trg70 : rows70.all targetCheck = true := by decide +kernel

def rows71 : List (List ℕ) := [[8,6,5,1],[8,6,6],[8,7,1,1,1,1,1],[8,7,2,1,1,1],[8,7,2,2,1],[8,7,3,1,1],[8,7,3,2],[8,7,4,1],[8,7,5],[8,8,1,1,1,1],[8,8,2,1,1]]
theorem src71 : rows71.all sourceCheck = true := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 20 X true)).sum = (2334427403083776000 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 20 X false)).sum = (2334427403083776000 : ℤ) := by decide +kernel
theorem trg71 : rows71.all targetCheck = true := by decide +kernel

def rows72 : List (List ℕ) := [[8,8,2,2],[8,8,3,1],[8,8,4],[9,1,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1],[9,2,2,2,1,1,1,1,1],[9,2,2,2,2,1,1,1],[9,2,2,2,2,2,1],[9,3,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1],[9,3,2,2,1,1,1,1]]
theorem src72 : rows72.all sourceCheck = true := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg72 : rows72.all targetCheck = true := by decide +kernel

def rows73 : List (List ℕ) := [[9,3,2,2,2,1,1],[9,3,2,2,2,2],[9,3,3,1,1,1,1,1],[9,3,3,2,1,1,1],[9,3,3,2,2,1],[9,3,3,3,1,1],[9,3,3,3,2],[9,4,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1],[9,4,2,2,1,1,1],[9,4,2,2,2,1],[9,4,3,1,1,1,1]]
theorem src73 : rows73.all sourceCheck = true := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg73 : rows73.all targetCheck = true := by decide +kernel

def rows74 : List (List ℕ) := [[9,4,3,2,1,1],[9,4,3,2,2],[9,4,3,3,1],[9,4,4,1,1,1],[9,4,4,2,1],[9,4,4,3],[9,5,1,1,1,1,1,1],[9,5,2,1,1,1,1],[9,5,2,2,1,1],[9,5,2,2,2],[9,5,3,1,1,1],[9,5,3,2,1]]
theorem src74 : rows74.all sourceCheck = true := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg74 : rows74.all targetCheck = true := by decide +kernel

def rows75 : List (List ℕ) := [[9,5,3,3],[9,5,4,1,1],[9,5,4,2],[9,5,5,1],[9,6,1,1,1,1,1],[9,6,2,1,1,1],[9,6,2,2,1],[9,6,3,1,1],[9,6,3,2],[9,6,4,1],[9,6,5],[9,7,1,1,1,1]]
theorem src75 : rows75.all sourceCheck = true := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg75 : rows75.all targetCheck = true := by decide +kernel

def rows76 : List (List ℕ) := [[9,7,2,1,1],[9,7,2,2],[9,7,3,1],[9,7,4],[9,8,1,1,1],[9,8,2,1],[9,8,3]]
theorem src76 : rows76.all sourceCheck = true := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg76 : rows76.all targetCheck = true := by decide +kernel

def rows77 : List (List ℕ) := [[9,9,1,1],[9,9,2],[10,1,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1,1],[10,2,2,1,1,1,1,1,1],[10,2,2,2,1,1,1,1],[10,2,2,2,2,1,1],[10,2,2,2,2,2],[10,3,1,1,1,1,1,1,1],[10,3,2,1,1,1,1,1],[10,3,2,2,1,1,1],[10,3,2,2,2,1]]
theorem src77 : rows77.all sourceCheck = true := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 20 X true)).sum = (2132721135739710996480 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 20 X false)).sum = (1673843378304154337280 : ℤ) := by decide +kernel
theorem trg77 : rows77.all targetCheck = true := by decide +kernel

def rows78 : List (List ℕ) := [[10,3,3,1,1,1,1],[10,3,3,2,1,1],[10,3,3,2,2],[10,3,3,3,1],[10,4,1,1,1,1,1,1],[10,4,2,1,1,1,1],[10,4,2,2,1,1],[10,4,2,2,2],[10,4,3,1,1,1],[10,4,3,2,1],[10,4,3,3],[10,4,4,1,1]]
theorem src78 : rows78.all sourceCheck = true := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 20 X true)).sum = (15921992031289344000 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 20 X false)).sum = (15597605096865792000 : ℤ) := by decide +kernel
theorem trg78 : rows78.all targetCheck = true := by decide +kernel

def rows79 : List (List ℕ) := [[10,4,4,2],[10,5,1,1,1,1,1],[10,5,2,1,1,1],[10,5,2,2,1],[10,5,3,1,1],[10,5,3,2],[10,5,4,1],[10,5,5],[10,6,1,1,1,1],[10,6,2,1,1],[10,6,2,2],[10,6,3,1]]
theorem src79 : rows79.all sourceCheck = true := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 20 X true)).sum = (12840856799156305920 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 20 X false)).sum = (6482872884454686720 : ℤ) := by decide +kernel
theorem trg79 : rows79.all targetCheck = true := by decide +kernel

def rows80 : List (List ℕ) := [[10,6,4],[10,7,1,1,1],[10,7,2,1],[10,7,3],[10,8,1,1],[10,8,2]]
theorem src80 : rows80.all sourceCheck = true := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 20 X true)).sum = (782004216913920000 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 20 X false)).sum = (782004216913920000 : ℤ) := by decide +kernel
theorem trg80 : rows80.all targetCheck = true := by decide +kernel

def rows81 : List (List ℕ) := [[10,9,1],[10,10],[11,1,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1],[11,2,2,2,1,1,1],[11,2,2,2,2,1],[11,3,1,1,1,1,1,1],[11,3,2,1,1,1,1],[11,3,2,2,1,1],[11,3,2,2,2],[11,3,3,1,1,1]]
theorem src81 : rows81.all sourceCheck = true := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 20 X true)).sum = (48658040163532800 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 20 X false)).sum = (1216451004088320000 : ℤ) := by decide +kernel
theorem trg81 : rows81.all targetCheck = true := by decide +kernel

def rows82 : List (List ℕ) := [[11,3,3,2,1],[11,3,3,3],[11,4,1,1,1,1,1],[11,4,2,1,1,1],[11,4,2,2,1],[11,4,3,1,1],[11,4,3,2],[11,4,4,1],[11,5,1,1,1,1],[11,5,2,1,1],[11,5,2,2],[11,5,3,1]]
theorem src82 : rows82.all sourceCheck = true := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg82 : rows82.all targetCheck = true := by decide +kernel

def rows83 : List (List ℕ) := [[11,5,4],[11,6,1,1,1],[11,6,2,1],[11,6,3],[11,7,1,1],[11,7,2],[11,8,1],[11,9],[12,1,1,1,1,1,1,1,1],[12,2,1,1,1,1,1,1],[12,2,2,1,1,1,1],[12,2,2,2,1,1]]
theorem src83 : rows83.all sourceCheck = true := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 20 X true)).sum = (107362662280473600000 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 20 X false)).sum = (107362662280473600000 : ℤ) := by decide +kernel
theorem trg83 : rows83.all targetCheck = true := by decide +kernel

def rows84 : List (List ℕ) := [[12,2,2,2,2],[12,3,1,1,1,1,1],[12,3,2,1,1,1],[12,3,2,2,1],[12,3,3,1,1],[12,3,3,2],[12,4,1,1,1,1],[12,4,2,1,1],[12,4,2,2],[12,4,3,1],[12,4,4],[12,5,1,1,1]]
theorem src84 : rows84.all sourceCheck = true := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 20 X true)).sum = (21059808008279040000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 20 X false)).sum = (21059808008279040000 : ℤ) := by decide +kernel
theorem trg84 : rows84.all targetCheck = true := by decide +kernel

def rows85 : List (List ℕ) := [[12,5,2,1],[12,5,3],[12,6,1,1],[12,6,2],[12,7,1],[12,8],[13,1,1,1,1,1,1,1],[13,2,1,1,1,1,1],[13,2,2,1,1,1],[13,2,2,2,1],[13,3,1,1,1,1],[13,3,2,1,1]]
theorem src85 : rows85.all sourceCheck = true := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 20 X true)).sum = (14151825600675840000 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 20 X false)).sum = (7889850712719360000 : ℤ) := by decide +kernel
theorem trg85 : rows85.all targetCheck = true := by decide +kernel

def rows86 : List (List ℕ) := [[13,3,2,2],[13,3,3,1],[13,4,1,1,1],[13,4,2,1],[13,4,3],[13,5,1,1],[13,5,2],[13,6,1],[13,7],[14,1,1,1,1,1,1],[14,2,1,1,1,1],[14,2,2,1,1]]
theorem src86 : rows86.all sourceCheck = true := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 20 X true)).sum = (1341215209635840000 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 20 X false)).sum = (865922998026240000 : ℤ) := by decide +kernel
theorem trg86 : rows86.all targetCheck = true := by decide +kernel

def rows87 : List (List ℕ) := [[14,2,2,2],[14,3,1,1,1],[14,3,2,1],[14,3,3],[14,4,1,1],[14,4,2],[14,5,1],[14,6],[15,1,1,1,1,1],[15,2,1,1,1],[15,2,2,1],[15,3,1,1]]
theorem src87 : rows87.all sourceCheck = true := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg87 : rows87.all targetCheck = true := by decide +kernel

def rows88 : List (List ℕ) := [[15,3,2],[15,4,1],[15,5],[16,1,1,1,1],[16,2,1,1],[16,2,2],[16,3,1],[16,4],[17,1,1,1],[17,2,1],[17,3],[18,1,1]]
theorem src88 : rows88.all sourceCheck = true := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 20 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 20 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg88 : rows88.all targetCheck = true := by decide +kernel

def rows89 : List (List ℕ) := [[18,2],[19,1],[20]]
theorem src89 : rows89.all sourceCheck = true := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 20 X true)).sum = (486580401635328000 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 20 X false)).sum = (486580401635328000 : ℤ) := by decide +kernel
theorem trg89 : rows89.all targetCheck = true := by decide +kernel

theorem cover : quickPartitionRows 20 20 = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 ++ rows43 ++ rows44 ++ rows45 ++ rows46 ++ rows47 ++ rows48 ++ rows49 ++ rows50 ++ rows51 ++ rows52 ++ rows53 ++ rows54 ++ rows55 ++ rows56 ++ rows57 ++ rows58 ++ rows59 ++ rows60 ++ rows61 ++ rows62 ++ rows63 ++ rows64 ++ rows65 ++ rows66 ++ rows67 ++ rows68 ++ rows69 ++ rows70 ++ rows71 ++ rows72 ++ rows73 ++ rows74 ++ rows75 ++ rows76 ++ rows77 ++ rows78 ++ rows79 ++ rows80 ++ rows81 ++ rows82 ++ rows83 ++ rows84 ++ rows85 ++ rows86 ++ rows87 ++ rows88 ++ rows89 := by decide +kernel

theorem source_all : (quickPartitionRows 20 20).all sourceCheck = true := by
  rw [cover]
  simp only [List.all_append,src0,src1,src2,src3,src4,src5,src6,src7,src8,src9,src10,src11,src12,src13,src14,src15,src16,src17,src18,src19,src20,src21,src22,src23,src24,src25,src26,src27,src28,src29,src30,src31,src32,src33,src34,src35,src36,src37,src38,src39,src40,src41,src42,src43,src44,src45,src46,src47,src48,src49,src50,src51,src52,src53,src54,src55,src56,src57,src58,src59,src60,src61,src62,src63,src64,src65,src66,src67,src68,src69,src70,src71,src72,src73,src74,src75,src76,src77,src78,src79,src80,src81,src82,src83,src84,src85,src86,src87,src88,src89,Bool.and_true]

theorem target_all : (quickPartitionRows 20 20).all targetCheck = true := by
  rw [cover]
  simp only [List.all_append,trg0,trg1,trg2,trg3,trg4,trg5,trg6,trg7,trg8,trg9,trg10,trg11,trg12,trg13,trg14,trg15,trg16,trg17,trg18,trg19,trg20,trg21,trg22,trg23,trg24,trg25,trg26,trg27,trg28,trg29,trg30,trg31,trg32,trg33,trg34,trg35,trg36,trg37,trg38,trg39,trg40,trg41,trg42,trg43,trg44,trg45,trg46,trg47,trg48,trg49,trg50,trg51,trg52,trg53,trg54,trg55,trg56,trg57,trg58,trg59,trg60,trg61,trg62,trg63,trg64,trg65,trg66,trg67,trg68,trg69,trg70,trg71,trg72,trg73,trg74,trg75,trg76,trg77,trg78,trg79,trg80,trg81,trg82,trg83,trg84,trg85,trg86,trg87,trg88,trg89,Bool.and_true]

theorem energy_all (p : Bool) : energy (quickClassCatalogue 20) (classSize 20) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,neg36,neg37,neg38,neg39,neg40,neg41,neg42,neg43,neg44,neg45,neg46,neg47,neg48,neg49,neg50,neg51,neg52,neg53,neg54,neg55,neg56,neg57,neg58,neg59,neg60,neg61,neg62,neg63,neg64,neg65,neg66,neg67,neg68,neg69,neg70,neg71,neg72,neg73,neg74,neg75,neg76,neg77,neg78,neg79,neg80,neg81,neg82,neg83,neg84,neg85,neg86,neg87,neg88,neg89,U]
    decide +kernel
  · simp only [List.map_append,List.sum_append,pos0,pos1,pos2,pos3,pos4,pos5,pos6,pos7,pos8,pos9,pos10,pos11,pos12,pos13,pos14,pos15,pos16,pos17,pos18,pos19,pos20,pos21,pos22,pos23,pos24,pos25,pos26,pos27,pos28,pos29,pos30,pos31,pos32,pos33,pos34,pos35,pos36,pos37,pos38,pos39,pos40,pos41,pos42,pos43,pos44,pos45,pos46,pos47,pos48,pos49,pos50,pos51,pos52,pos53,pos54,pos55,pos56,pos57,pos58,pos59,pos60,pos61,pos62,pos63,pos64,pos65,pos66,pos67,pos68,pos69,pos70,pos71,pos72,pos73,pos74,pos75,pos76,pos77,pos78,pos79,pos80,pos81,pos82,pos83,pos84,pos85,pos86,pos87,pos88,pos89,U]
    decide +kernel

#print axioms target_all
end
end KiwiLean.S0047.FiniteAtlas20
