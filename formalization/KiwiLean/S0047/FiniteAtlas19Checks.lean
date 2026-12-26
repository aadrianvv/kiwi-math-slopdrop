import KiwiLean.S0047.FiniteAtlas19Data
namespace KiwiLean.S0047.FiniteAtlas19
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 19 X true)).sum = (11942511166776681255105796000000 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 19 X false)).sum = (11942510354167504888481796000000 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 19 X true)).sum = (590940739116000000 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 19 X false)).sum = (590940739116000000 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 19 X true)).sum = (12803559250001043888000000 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 19 X false)).sum = (12712989806195475888000000 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 19 X true)).sum = (1406438959096080000000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 19 X false)).sum = (1406438959096080000000 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 19 X true)).sum = (296673026576504760000000 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 19 X false)).sum = (45566755454034360000000 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 19 X true)).sum = (301681156726109160000000 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 19 X false)).sum = (301681156726109160000000 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 19 X true)).sum = (1819953508479266160000000 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 19 X false)).sum = (1800247189936955760000000 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 19 X true)).sum = (5430260821069964880000000 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 19 X false)).sum = (5430260821069964880000000 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 19 X true)).sum = (6860439914894521956000000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 19 X false)).sum = (6715598473608540516000000 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 19 X true)).sum = (2262608675445818700000000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 19 X false)).sum = (2262608675445818700000000 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 19 X true)).sum = (1945759748116248001938000000 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 19 X false)).sum = (1945767523395511753938000000 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 19 X true)).sum = (233025352560000000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 19 X false)).sum = (233025352560000000 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 19 X true)).sum = (152370772455381480000000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 19 X false)).sum = (157497330211701480000000 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 19 X true)).sum = (1631173987671228000000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 19 X false)).sum = (4466626477621308000000 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1],[3,2,2,2,2,2,2,1,1,1,1],[3,2,2,2,2,2,2,2,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 19 X true)).sum = (82806002432185032000000 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 19 X false)).sum = (83040891987565512000000 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 19 X true)).sum = (3343796033660082000000 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 19 X false)).sum = (4576966199407602000000 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 19 X true)).sum = (726166653954930988800000 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 19 X false)).sum = (726065099286996268800000 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,1,1,1,1,1,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 19 X true)).sum = (208188118384646400000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 19 X false)).sum = (136176626576390400000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[3,3,2,2,2,1,1,1,1,1,1,1],[3,3,2,2,2,2,1,1,1,1,1],[3,3,2,2,2,2,2,1,1,1],[3,3,2,2,2,2,2,2,1],[3,3,3,1,1,1,1,1,1,1,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 19 X true)).sum = (832701844778003200000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 19 X false)).sum = (780114481405459200000 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[3,3,3,2,1,1,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1],[3,3,3,2,2,2,2,1,1],[3,3,3,2,2,2,2,2],[3,3,3,3,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1],[3,3,3,3,2,2,1,1,1],[3,3,3,3,2,2,2,1],[3,3,3,3,3,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 19 X true)).sum = (9727554834885888000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 19 X false)).sum = (12918325127355648000 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel

def rows20 : List (List ℕ) := [[3,3,3,3,3,2,1,1],[3,3,3,3,3,2,2],[3,3,3,3,3,3,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 19 X true)).sum = (109181159127040000 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 19 X false)).sum = (133283983472640000 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 19 X true)).sum = (770331744000000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 19 X false)).sum = (770331744000000 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 19 X true)).sum = (7311496686919981920000000 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 19 X false)).sum = (7314573083772820320000000 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 19 X true)).sum = (614091392040672000000 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 19 X false)).sum = (1134712397905632000000 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[4,2,2,2,2,2,1,1,1,1,1],[4,2,2,2,2,2,2,1,1,1],[4,2,2,2,2,2,2,2,1],[4,3,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 19 X true)).sum = (7391015956724400000000 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 19 X false)).sum = (7391015956724400000000 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1],[4,3,2,2,2,2,2,1,1],[4,3,2,2,2,2,2,2],[4,3,3,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1],[4,3,3,2,2,2,1,1,1],[4,3,3,2,2,2,2,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 19 X true)).sum = (886467869493478272000 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 19 X false)).sum = (1007060285670671232000 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[4,3,3,3,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1],[4,3,3,3,2,2,1,1],[4,3,3,3,2,2,2],[4,3,3,3,3,1,1,1],[4,3,3,3,3,2,1],[4,3,3,3,3,3],[4,4,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 19 X true)).sum = (203755651515717170688000 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 19 X false)).sum = (203523395398625981952000 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[4,4,2,2,2,1,1,1,1,1],[4,4,2,2,2,2,1,1,1],[4,4,2,2,2,2,2,1],[4,4,3,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1],[4,4,3,2,2,2,1,1],[4,4,3,2,2,2,2],[4,4,3,3,1,1,1,1,1],[4,4,3,3,2,1,1,1],[4,4,3,3,2,2,1],[4,4,3,3,3,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 19 X true)).sum = (464163188776455168000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 19 X false)).sum = (446729107384175616000 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[4,4,3,3,3,2],[4,4,4,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1],[4,4,4,2,2,1,1,1],[4,4,4,2,2,2,1],[4,4,4,3,1,1,1,1],[4,4,4,3,2,1,1],[4,4,4,3,2,2],[4,4,4,3,3,1],[4,4,4,4,1,1,1],[4,4,4,4,2,1],[4,4,4,4,3]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 19 X true)).sum = (20417758678437120000 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 19 X false)).sum = (33190494221364480000 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[5,2,2,2,2,2,1,1,1,1],[5,2,2,2,2,2,2,1,1],[5,2,2,2,2,2,2,2],[5,3,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1],[5,3,2,2,2,2,1,1,1],[5,3,2,2,2,2,2,1],[5,3,3,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[5,3,3,2,2,1,1,1,1],[5,3,3,2,2,2,1,1],[5,3,3,2,2,2,2],[5,3,3,3,1,1,1,1,1],[5,3,3,3,2,1,1,1],[5,3,3,3,2,2,1],[5,3,3,3,3,1,1],[5,3,3,3,3,2],[5,4,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[5,4,2,2,2,2,1,1],[5,4,2,2,2,2,2],[5,4,3,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1],[5,4,3,2,2,1,1,1],[5,4,3,2,2,2,1],[5,4,3,3,1,1,1,1],[5,4,3,3,2,1,1],[5,4,3,3,2,2],[5,4,3,3,3,1],[5,4,4,1,1,1,1,1,1],[5,4,4,2,1,1,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[5,4,4,2,2,1,1],[5,4,4,2,2,2],[5,4,4,3,1,1,1],[5,4,4,3,2,1],[5,4,4,3,3],[5,4,4,4,1,1],[5,4,4,4,2],[5,5,1,1,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1],[5,5,2,2,2,1,1,1],[5,5,2,2,2,2,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[5,5,3,1,1,1,1,1,1],[5,5,3,2,1,1,1,1],[5,5,3,2,2,1,1],[5,5,3,2,2,2],[5,5,3,3,1,1,1],[5,5,3,3,2,1],[5,5,3,3,3],[5,5,4,1,1,1,1,1],[5,5,4,2,1,1,1],[5,5,4,2,2,1],[5,5,4,3,1,1],[5,5,4,3,2]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[5,5,4,4,1],[5,5,5,1,1,1,1],[5,5,5,2,1,1],[5,5,5,2,2],[5,5,5,3,1],[5,5,5,4],[6,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1],[6,2,2,2,2,2,1,1,1]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 19 X true)).sum = (7264163463670713600000 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 19 X false)).sum = (6947142458313657600000 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[6,2,2,2,2,2,2,1],[6,3,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1],[6,3,2,2,2,2,1,1],[6,3,2,2,2,2,2],[6,3,3,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1],[6,3,3,2,2,1,1,1],[6,3,3,2,2,2,1],[6,3,3,3,1,1,1,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 19 X true)).sum = (389154774716547840000 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 19 X false)).sum = (394910926469579520000 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[6,3,3,3,2,1,1],[6,3,3,3,2,2],[6,3,3,3,3,1],[6,4,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1],[6,4,2,2,2,1,1,1],[6,4,2,2,2,2,1],[6,4,3,1,1,1,1,1,1],[6,4,3,2,1,1,1,1],[6,4,3,2,2,1,1],[6,4,3,2,2,2]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 19 X true)).sum = (163782439947270144000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 19 X false)).sum = (161147868813195264000 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[6,4,3,3,1,1,1],[6,4,3,3,2,1],[6,4,3,3,3],[6,4,4,1,1,1,1,1],[6,4,4,2,1,1,1],[6,4,4,2,2,1],[6,4,4,3,1,1],[6,4,4,3,2],[6,4,4,4,1],[6,5,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1],[6,5,2,2,1,1,1,1]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 19 X true)).sum = (432641061844992000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 19 X false)).sum = (1154502110361600000 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel

def rows40 : List (List ℕ) := [[6,5,2,2,2,1,1],[6,5,2,2,2,2],[6,5,3,1,1,1,1,1],[6,5,3,2,1,1,1],[6,5,3,2,2,1],[6,5,3,3,1,1],[6,5,3,3,2],[6,5,4,1,1,1,1],[6,5,4,2,1,1],[6,5,4,2,2],[6,5,4,3,1],[6,5,4,4]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[6,5,5,1,1,1],[6,5,5,2,1],[6,5,5,3],[6,6,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1],[6,6,2,2,1,1,1],[6,6,2,2,2,1],[6,6,3,1,1,1,1],[6,6,3,2,1,1],[6,6,3,2,2],[6,6,3,3,1],[6,6,4,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 19 X true)).sum = (3963120136335360000 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 19 X false)).sum = (2418420448604160000 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by decide +kernel

def rows42 : List (List ℕ) := [[6,6,4,2,1],[6,6,4,3],[6,6,5,1,1],[6,6,5,2],[6,6,6,1],[7,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1],[7,2,2,2,2,2,1,1],[7,2,2,2,2,2,2]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 19 X true)).sum = (740285991208737792000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 19 X false)).sum = (758102697834273792000 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[7,3,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1],[7,3,2,2,2,1,1,1],[7,3,2,2,2,2,1],[7,3,3,1,1,1,1,1,1],[7,3,3,2,1,1,1,1],[7,3,3,2,2,1,1],[7,3,3,2,2,2],[7,3,3,3,1,1,1],[7,3,3,3,2,1],[7,3,3,3,3]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 19 X true)).sum = (33516523740091392000 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 19 X false)).sum = (34816002352395264000 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[7,4,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1],[7,4,2,2,1,1,1,1],[7,4,2,2,2,1,1],[7,4,2,2,2,2],[7,4,3,1,1,1,1,1],[7,4,3,2,1,1,1],[7,4,3,2,2,1],[7,4,3,3,1,1],[7,4,3,3,2],[7,4,4,1,1,1,1],[7,4,4,2,1,1]]
theorem src44 : rows44.all sourceCheck = true := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 19 X true)).sum = (2731584174359040000 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 19 X false)).sum = (1694704508969472000 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by decide +kernel

def rows45 : List (List ℕ) := [[7,4,4,2,2],[7,4,4,3,1],[7,4,4,4],[7,5,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1],[7,5,2,2,1,1,1],[7,5,2,2,2,1],[7,5,3,1,1,1,1],[7,5,3,2,1,1],[7,5,3,2,2],[7,5,3,3,1],[7,5,4,1,1,1]]
theorem src45 : rows45.all sourceCheck = true := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 19 X true)).sum = (19912144412160000 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 19 X false)).sum = (112594125676032000 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by decide +kernel

def rows46 : List (List ℕ) := [[7,5,4,2,1],[7,5,4,3],[7,5,5,1,1],[7,5,5,2],[7,6,1,1,1,1,1,1],[7,6,2,1,1,1,1],[7,6,2,2,1,1],[7,6,2,2,2],[7,6,3,1,1,1],[7,6,3,2,1],[7,6,3,3],[7,6,4,1,1]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 19 X true)).sum = (321007903856640000 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 19 X false)).sum = (321007903856640000 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[7,6,4,2],[7,6,5,1],[7,6,6],[7,7,1,1,1,1,1],[7,7,2,1,1,1],[7,7,2,2,1],[7,7,3,1,1],[7,7,3,2],[7,7,4,1],[7,7,5],[8,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 19 X true)).sum = (1011987961141248000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 19 X false)).sum = (988817465825280000 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by decide +kernel

def rows48 : List (List ℕ) := [[8,2,2,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1],[8,2,2,2,2,1,1,1],[8,2,2,2,2,2,1],[8,3,1,1,1,1,1,1,1,1],[8,3,2,1,1,1,1,1,1],[8,3,2,2,1,1,1,1],[8,3,2,2,2,1,1],[8,3,2,2,2,2],[8,3,3,1,1,1,1,1],[8,3,3,2,1,1,1],[8,3,3,2,2,1]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 19 X true)).sum = (628222122220492800000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 19 X false)).sum = (628222122220492800000 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[8,3,3,3,1,1],[8,3,3,3,2],[8,4,1,1,1,1,1,1,1],[8,4,2,1,1,1,1,1],[8,4,2,2,1,1,1],[8,4,2,2,2,1],[8,4,3,1,1,1,1],[8,4,3,2,1,1],[8,4,3,2,2],[8,4,3,3,1],[8,4,4,1,1,1],[8,4,4,2,1]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 19 X true)).sum = (1249812226510848000 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 19 X false)).sum = (1249812226510848000 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[8,4,4,3],[8,5,1,1,1,1,1,1],[8,5,2,1,1,1,1],[8,5,2,2,1,1],[8,5,2,2,2],[8,5,3,1,1,1],[8,5,3,2,1],[8,5,3,3],[8,5,4,1,1],[8,5,4,2],[8,5,5,1],[8,6,1,1,1,1,1]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 19 X true)).sum = (43927397369856000 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 19 X false)).sum = (43927397369856000 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[8,6,2,1,1,1],[8,6,2,2,1],[8,6,3,1,1],[8,6,3,2],[8,6,4,1],[8,6,5],[8,7,1,1,1,1],[8,7,2,1,1],[8,7,2,2],[8,7,3,1],[8,7,4],[8,8,1,1,1]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 19 X true)).sum = (1289824239255552000 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 19 X false)).sum = (1289824239255552000 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel

def rows52 : List (List ℕ) := [[8,8,2,1],[8,8,3],[9,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1],[9,2,2,2,1,1,1,1],[9,2,2,2,2,1,1],[9,2,2,2,2,2],[9,3,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1],[9,3,2,2,1,1,1],[9,3,2,2,2,1]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 19 X true)).sum = (940694243255230464000 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 19 X false)).sum = (930835817285197824000 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[9,3,3,1,1,1,1],[9,3,3,2,1,1],[9,3,3,2,2],[9,3,3,3,1],[9,4,1,1,1,1,1,1],[9,4,2,1,1,1,1],[9,4,2,2,1,1],[9,4,2,2,2],[9,4,3,1,1,1],[9,4,3,2,1],[9,4,3,3],[9,4,4,1,1]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 19 X true)).sum = (124356668147712000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 19 X false)).sum = (383332245424128000 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[9,4,4,2],[9,5,1,1,1,1,1],[9,5,2,1,1,1],[9,5,2,2,1],[9,5,3,1,1],[9,5,3,2],[9,5,4,1],[9,5,5],[9,6,1,1,1,1],[9,6,2,1,1],[9,6,2,2],[9,6,3,1]]
theorem src54 : rows54.all sourceCheck = true := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 19 X true)).sum = (10137091700736000 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 19 X false)).sum = (28158588057600000 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by decide +kernel

def rows55 : List (List ℕ) := [[9,6,4],[9,7,1,1,1],[9,7,2,1],[9,7,3],[9,8,1,1],[9,8,2]]
theorem src55 : rows55.all sourceCheck = true := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 19 X true)).sum = (29284931579904000 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 19 X false)).sum = (47306427936768000 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by decide +kernel

def rows56 : List (List ℕ) := [[9,9,1],[10,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1],[10,2,2,1,1,1,1,1],[10,2,2,2,1,1,1],[10,2,2,2,2,1],[10,3,1,1,1,1,1,1],[10,3,2,1,1,1,1],[10,3,2,2,1,1],[10,3,2,2,2],[10,3,3,1,1,1],[10,3,3,2,1]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 19 X true)).sum = (3003582726144000 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 19 X false)).sum = (27032244535296000 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[10,3,3,3],[10,4,1,1,1,1,1],[10,4,2,1,1,1],[10,4,2,2,1],[10,4,3,1,1],[10,4,3,2],[10,4,4,1],[10,5,1,1,1,1],[10,5,2,1,1],[10,5,2,2],[10,5,3,1],[10,5,4]]
theorem src57 : rows57.all sourceCheck = true := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by decide +kernel

def rows58 : List (List ℕ) := [[10,6,1,1,1],[10,6,2,1],[10,6,3],[10,7,1,1],[10,7,2],[10,8,1],[10,9],[11,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1],[11,2,2,1,1,1,1],[11,2,2,2,1,1],[11,2,2,2,2]]
theorem src58 : rows58.all sourceCheck = true := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 19 X true)).sum = (18844524345314304000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 19 X false)).sum = (20763989241375744000 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by decide +kernel

def rows59 : List (List ℕ) := [[11,3,1,1,1,1,1],[11,3,2,1,1,1],[11,3,2,2,1],[11,3,3,1,1],[11,3,3,2],[11,4,1,1,1,1],[11,4,2,1,1],[11,4,2,2],[11,4,3,1],[11,4,4],[11,5,1,1,1],[11,5,2,1]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 19 X true)).sum = (120262769722368000 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 19 X false)).sum = (20734960296960000 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[11,5,3],[11,6,1,1],[11,6,2],[11,7,1],[11,8],[12,1,1,1,1,1,1,1],[12,2,1,1,1,1,1],[12,2,2,1,1,1],[12,2,2,2,1],[12,3,1,1,1,1],[12,3,2,1,1],[12,3,2,2]]
theorem src60 : rows60.all sourceCheck = true := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 19 X true)).sum = (780980268257280000 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 19 X false)).sum = (774661042262016000 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by decide +kernel

def rows61 : List (List ℕ) := [[12,3,3,1],[12,4,1,1,1],[12,4,2,1],[12,4,3],[12,5,1,1],[12,5,2],[12,6,1],[12,7],[13,1,1,1,1,1,1],[13,2,1,1,1,1],[13,2,2,1,1],[13,2,2,2]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 19 X true)).sum = (163480716951552000 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 19 X false)).sum = (163480716951552000 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel

def rows62 : List (List ℕ) := [[13,3,1,1,1],[13,3,2,1],[13,3,3],[13,4,1,1],[13,4,2],[13,5,1],[13,6],[14,1,1,1,1,1],[14,2,1,1,1],[14,2,2,1],[14,3,1,1],[14,3,2]]
theorem src62 : rows62.all sourceCheck = true := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg62 : rows62.all targetCheck = true := by decide +kernel

def rows63 : List (List ℕ) := [[14,4,1],[14,5],[15,1,1,1,1],[15,2,1,1],[15,2,2],[15,3,1],[15,4],[16,1,1,1],[16,2,1],[16,3],[17,1,1],[17,2]]
theorem src63 : rows63.all sourceCheck = true := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 19 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 19 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg63 : rows63.all targetCheck = true := by decide +kernel

def rows64 : List (List ℕ) := [[18,1],[19]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 19 X true)).sum = (27032244535296000 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 19 X false)).sum = (27032244535296000 : ℤ) := by decide +kernel
theorem trg64 : rows64.all targetCheck = true := by decide +kernel

theorem cover : quickPartitionRows 19 19 = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 ++ rows43 ++ rows44 ++ rows45 ++ rows46 ++ rows47 ++ rows48 ++ rows49 ++ rows50 ++ rows51 ++ rows52 ++ rows53 ++ rows54 ++ rows55 ++ rows56 ++ rows57 ++ rows58 ++ rows59 ++ rows60 ++ rows61 ++ rows62 ++ rows63 ++ rows64 := by decide +kernel

theorem source_all : (quickPartitionRows 19 19).all sourceCheck = true := by
  rw [cover]
  simp only [List.all_append,src0,src1,src2,src3,src4,src5,src6,src7,src8,src9,src10,src11,src12,src13,src14,src15,src16,src17,src18,src19,src20,src21,src22,src23,src24,src25,src26,src27,src28,src29,src30,src31,src32,src33,src34,src35,src36,src37,src38,src39,src40,src41,src42,src43,src44,src45,src46,src47,src48,src49,src50,src51,src52,src53,src54,src55,src56,src57,src58,src59,src60,src61,src62,src63,src64,Bool.and_true]

theorem target_all : (quickPartitionRows 19 19).all targetCheck = true := by
  rw [cover]
  simp only [List.all_append,trg0,trg1,trg2,trg3,trg4,trg5,trg6,trg7,trg8,trg9,trg10,trg11,trg12,trg13,trg14,trg15,trg16,trg17,trg18,trg19,trg20,trg21,trg22,trg23,trg24,trg25,trg26,trg27,trg28,trg29,trg30,trg31,trg32,trg33,trg34,trg35,trg36,trg37,trg38,trg39,trg40,trg41,trg42,trg43,trg44,trg45,trg46,trg47,trg48,trg49,trg50,trg51,trg52,trg53,trg54,trg55,trg56,trg57,trg58,trg59,trg60,trg61,trg62,trg63,trg64,Bool.and_true]

theorem energy_all (p : Bool) : energy (quickClassCatalogue 19) (classSize 19) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,neg36,neg37,neg38,neg39,neg40,neg41,neg42,neg43,neg44,neg45,neg46,neg47,neg48,neg49,neg50,neg51,neg52,neg53,neg54,neg55,neg56,neg57,neg58,neg59,neg60,neg61,neg62,neg63,neg64,U]
    decide +kernel
  · simp only [List.map_append,List.sum_append,pos0,pos1,pos2,pos3,pos4,pos5,pos6,pos7,pos8,pos9,pos10,pos11,pos12,pos13,pos14,pos15,pos16,pos17,pos18,pos19,pos20,pos21,pos22,pos23,pos24,pos25,pos26,pos27,pos28,pos29,pos30,pos31,pos32,pos33,pos34,pos35,pos36,pos37,pos38,pos39,pos40,pos41,pos42,pos43,pos44,pos45,pos46,pos47,pos48,pos49,pos50,pos51,pos52,pos53,pos54,pos55,pos56,pos57,pos58,pos59,pos60,pos61,pos62,pos63,pos64,U]
    decide +kernel

#print axioms target_all
end
end KiwiLean.S0047.FiniteAtlas19
