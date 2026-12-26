import KiwiLean.S0047.FiniteAtlas17Data
namespace KiwiLean.S0047.FiniteAtlas17
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 17 X true)).sum = (563902017255079663917802500 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 17 X false)).sum = (563901554381285372327302500 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 17 X true)).sum = (3229539817140000 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 17 X false)).sum = (3229539817140000 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 17 X true)).sum = (5869491632485421850000 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 17 X false)).sum = (5743984116274144650000 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 17 X true)).sum = (4408321850396100000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 17 X false)).sum = (4408321850396100000 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 17 X true)).sum = (70890370707531375000 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 17 X false)).sum = (51142684590372375000 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1],[2,2,2,2,2,2,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 17 X true)).sum = (1964471656057460550000 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 17 X false)).sum = (1963343216850765750000 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1],[2,2,2,2,2,2,2,2,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 17 X true)).sum = (3002060527306403062500 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 17 X false)).sum = (2998769246286876562500 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 17 X true)).sum = (14691005612302920264000 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 17 X false)).sum = (14692030661535953544000 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 17 X true)).sum = (406765568664000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 17 X false)).sum = (406765568664000 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel

def rows9 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,1,1,1,1,1,1,1,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 17 X true)).sum = (18273430503199872000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 17 X false)).sum = (20297245655598912000 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1],[3,2,2,2,2,2,1,1,1,1],[3,2,2,2,2,2,2,1,1],[3,2,2,2,2,2,2,2]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 17 X true)).sum = (10322544346937222400 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 17 X false)).sum = (10619921267289734400 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,1,1,1,1,1,1,1,1,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 17 X true)).sum = (6310074839088384000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 17 X false)).sum = (6323443431911424000 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1],[3,3,2,2,2,1,1,1,1,1],[3,3,2,2,2,2,1,1,1],[3,3,2,2,2,2,2,1],[3,3,3,1,1,1,1,1,1,1,1],[3,3,3,2,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1],[3,3,3,2,2,2,1,1],[3,3,3,2,2,2,2],[3,3,3,3,1,1,1,1,1],[3,3,3,3,2,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 17 X true)).sum = (68329530978508800 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 17 X false)).sum = (97734507065395200 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,3,3,3,2,2,1],[3,3,3,3,3,1,1],[3,3,3,3,3,2],[4,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1,1,1,1,1],[4,2,2,2,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1],[4,2,2,2,2,2,1,1,1],[4,2,2,2,2,2,2,1],[4,3,1,1,1,1,1,1,1,1,1,1],[4,3,2,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 17 X true)).sum = (38402654234366822400 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 17 X false)).sum = (39860576246281190400 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[4,3,2,2,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1],[4,3,2,2,2,2,1,1],[4,3,2,2,2,2,2],[4,3,3,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1],[4,3,3,2,2,1,1,1],[4,3,3,2,2,2,1],[4,3,3,3,1,1,1,1],[4,3,3,3,2,1,1],[4,3,3,3,2,2],[4,3,3,3,3,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 17 X true)).sum = (173858347568505600 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 17 X false)).sum = (165734594913888000 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1],[4,4,2,2,2,1,1,1],[4,4,2,2,2,2,1],[4,4,3,1,1,1,1,1,1],[4,4,3,2,1,1,1,1],[4,4,3,2,2,1,1],[4,4,3,2,2,2],[4,4,3,3,1,1,1],[4,4,3,3,2,1],[4,4,3,3,3]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 17 X true)).sum = (252501301055203200 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 17 X false)).sum = (272462034910665600 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[4,4,4,1,1,1,1,1],[4,4,4,2,1,1,1],[4,4,4,2,2,1],[4,4,4,3,1,1],[4,4,4,3,2],[4,4,4,4,1],[5,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,1,1,1,1,1,1,1,1,1,1],[5,2,2,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1],[5,2,2,2,2,2,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 17 X true)).sum = (3094082457265800000 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 17 X false)).sum = (3026585771543880000 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[5,2,2,2,2,2,2],[5,3,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1],[5,3,2,2,2,1,1,1],[5,3,2,2,2,2,1],[5,3,3,1,1,1,1,1,1],[5,3,3,2,1,1,1,1],[5,3,3,2,2,1,1],[5,3,3,2,2,2],[5,3,3,3,1,1,1],[5,3,3,3,2,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 17 X true)).sum = (152137352035468800 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 17 X false)).sum = (141599123957491200 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[5,3,3,3,3],[5,4,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1],[5,4,2,2,1,1,1,1],[5,4,2,2,2,1,1],[5,4,2,2,2,2],[5,4,3,1,1,1,1,1],[5,4,3,2,1,1,1],[5,4,3,2,2,1],[5,4,3,3,1,1],[5,4,3,3,2],[5,4,4,1,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 17 X true)).sum = (6748016257382400 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 17 X false)).sum = (11024169559603200 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[5,4,4,2,1,1],[5,4,4,2,2],[5,4,4,3,1],[5,4,4,4],[5,5,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1],[5,5,2,2,1,1,1],[5,5,2,2,2,1],[5,5,3,1,1,1,1],[5,5,3,2,1,1],[5,5,3,2,2],[5,5,3,3,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 17 X true)).sum = (683216268134400 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 17 X false)).sum = (303816344832000 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel

def rows20 : List (List ℕ) := [[5,5,4,1,1,1],[5,5,4,2,1],[5,5,4,3],[5,5,5,1,1],[5,5,5,2],[6,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1],[6,2,2,2,2,1,1,1],[6,2,2,2,2,2,1],[6,3,1,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 17 X true)).sum = (1795651480116748800 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 17 X false)).sum = (1920764532949516800 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[6,3,2,1,1,1,1,1,1],[6,3,2,2,1,1,1,1],[6,3,2,2,2,1,1],[6,3,2,2,2,2],[6,3,3,1,1,1,1,1],[6,3,3,2,1,1,1],[6,3,3,2,2,1],[6,3,3,3,1,1],[6,3,3,3,2],[6,4,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1],[6,4,2,2,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 17 X true)).sum = (14855260733913600 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 17 X false)).sum = (21909728057817600 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[6,4,2,2,2,1],[6,4,3,1,1,1,1],[6,4,3,2,1,1],[6,4,3,2,2],[6,4,3,3,1],[6,4,4,1,1,1],[6,4,4,2,1],[6,4,4,3],[6,5,1,1,1,1,1,1],[6,5,2,1,1,1,1],[6,5,2,2,1,1],[6,5,2,2,2]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 17 X true)).sum = (2629863921484800 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 17 X false)).sum = (2896629492556800 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[6,5,3,1,1,1],[6,5,3,2,1],[6,5,3,3],[6,5,4,1,1],[6,5,4,2],[6,5,5,1],[6,6,1,1,1,1,1],[6,6,2,1,1,1],[6,6,2,2,1],[6,6,3,1,1],[6,6,3,2],[6,6,4,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 17 X true)).sum = (1505743445606400 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 17 X false)).sum = (4019267937484800 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[6,6,5],[7,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1],[7,2,2,2,1,1,1,1],[7,2,2,2,2,1,1],[7,2,2,2,2,2],[7,3,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1],[7,3,2,2,1,1,1],[7,3,2,2,2,1],[7,3,3,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 17 X true)).sum = (3952082534400 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 17 X false)).sum = (98802063360000 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[7,3,3,2,1,1],[7,3,3,2,2],[7,3,3,3,1],[7,4,1,1,1,1,1,1],[7,4,2,1,1,1,1],[7,4,2,2,1,1],[7,4,2,2,2],[7,4,3,1,1,1],[7,4,3,2,1],[7,4,3,3],[7,4,4,1,1],[7,4,4,2]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 17 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 17 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[7,5,1,1,1,1,1],[7,5,2,1,1,1],[7,5,2,2,1],[7,5,3,1,1],[7,5,3,2],[7,5,4,1],[7,5,5],[7,6,1,1,1,1],[7,6,2,1,1],[7,6,2,2],[7,6,3,1],[7,6,4]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 17 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 17 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[7,7,1,1,1],[7,7,2,1],[7,7,3],[8,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1],[8,2,2,2,1,1,1],[8,2,2,2,2,1],[8,3,1,1,1,1,1,1],[8,3,2,1,1,1,1],[8,3,2,2,1,1],[8,3,2,2,2]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 17 X true)).sum = (121008938623372800 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 17 X false)).sum = (147329808302476800 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[8,3,3,1,1,1],[8,3,3,2,1],[8,3,3,3],[8,4,1,1,1,1,1],[8,4,2,1,1,1],[8,4,2,2,1],[8,4,3,1,1],[8,4,3,2],[8,4,4,1],[8,5,1,1,1,1],[8,5,2,1,1],[8,5,2,2]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 17 X true)).sum = (1366803044006400 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 17 X false)).sum = (2137459138214400 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[8,5,3,1],[8,5,4],[8,6,1,1,1],[8,6,2,1],[8,6,3],[8,7,1,1],[8,7,2],[8,8,1],[9,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1],[9,2,2,1,1,1,1],[9,2,2,2,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 17 X true)).sum = (325305793612800 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 17 X false)).sum = (710633840716800 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[9,2,2,2,2],[9,3,1,1,1,1,1],[9,3,2,1,1,1],[9,3,2,2,1],[9,3,3,1,1],[9,3,3,2],[9,4,1,1,1,1],[9,4,2,1,1],[9,4,2,2],[9,4,3,1],[9,4,4],[9,5,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 17 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 17 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[9,5,2,1],[9,5,3],[9,6,1,1],[9,6,2],[9,7,1],[9,8],[10,1,1,1,1,1,1,1],[10,2,1,1,1,1,1],[10,2,2,1,1,1],[10,2,2,2,1],[10,3,1,1,1,1],[10,3,2,1,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 17 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 17 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[10,3,2,2],[10,3,3,1],[10,4,1,1,1],[10,4,2,1],[10,4,3],[10,5,1,1],[10,5,2],[10,6,1],[10,7],[11,1,1,1,1,1,1],[11,2,1,1,1,1],[11,2,2,1,1]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 17 X true)).sum = (3276635701248000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 17 X false)).sum = (4012441613107200 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[11,2,2,2],[11,3,1,1,1],[11,3,2,1],[11,3,3],[11,4,1,1],[11,4,2],[11,5,1],[11,6],[12,1,1,1,1,1],[12,2,1,1,1],[12,2,2,1],[12,3,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 17 X true)).sum = (1269696334233600 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 17 X false)).sum = (1180594837094400 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[12,3,2],[12,4,1],[12,5],[13,1,1,1,1],[13,2,1,1],[13,2,2],[13,3,1],[13,4],[14,1,1,1],[14,2,1],[14,3],[15,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 17 X true)).sum = (142274971238400 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 17 X false)).sum = (142274971238400 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[15,2],[16,1],[17]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 17 X true)).sum = (88921857024000 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 17 X false)).sum = (88921857024000 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

theorem cover : quickPartitionRows 17 17 = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 := by decide +kernel

theorem source_all : (quickPartitionRows 17 17).all sourceCheck = true := by
  rw [cover]
  simp only [List.all_append,src0,src1,src2,src3,src4,src5,src6,src7,src8,src9,src10,src11,src12,src13,src14,src15,src16,src17,src18,src19,src20,src21,src22,src23,src24,src25,src26,src27,src28,src29,src30,src31,src32,src33,src34,src35,Bool.and_true]

theorem target_all : (quickPartitionRows 17 17).all targetCheck = true := by
  rw [cover]
  simp only [List.all_append,trg0,trg1,trg2,trg3,trg4,trg5,trg6,trg7,trg8,trg9,trg10,trg11,trg12,trg13,trg14,trg15,trg16,trg17,trg18,trg19,trg20,trg21,trg22,trg23,trg24,trg25,trg26,trg27,trg28,trg29,trg30,trg31,trg32,trg33,trg34,trg35,Bool.and_true]

theorem energy_all (p : Bool) : energy (quickClassCatalogue 17) (classSize 17) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,U]
    decide +kernel
  · simp only [List.map_append,List.sum_append,pos0,pos1,pos2,pos3,pos4,pos5,pos6,pos7,pos8,pos9,pos10,pos11,pos12,pos13,pos14,pos15,pos16,pos17,pos18,pos19,pos20,pos21,pos22,pos23,pos24,pos25,pos26,pos27,pos28,pos29,pos30,pos31,pos32,pos33,pos34,pos35,U]
    decide +kernel

#print axioms target_all
end
end KiwiLean.S0047.FiniteAtlas17
