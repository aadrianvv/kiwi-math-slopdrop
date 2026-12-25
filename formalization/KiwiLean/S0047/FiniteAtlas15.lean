import KiwiLean.S0047.FiniteAtlas15Data
namespace KiwiLean.S0047.FiniteAtlas15
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 15 X true)).sum = (7356426919002347929600 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 15 X false)).sum = (7356326444014894055424 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 15 X true)).sum = (9005778862080 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 15 X false)).sum = (9005778862080 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 15 X true)).sum = (351225375621120 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 15 X false)).sum = (351225375621120 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1],[2,2,2,2,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 15 X true)).sum = (64391318863872000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 15 X false)).sum = (64391318863872000 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1],[2,2,2,2,2,2,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 15 X true)).sum = (649064494147829760 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 15 X false)).sum = (649064494147829760 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,2,2,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 15 X true)).sum = (173856560932454400 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 15 X false)).sum = (173856560932454400 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 15 X true)).sum = (14646533327253667840 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 15 X false)).sum = (14651735434592256000 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1],[3,2,2,1,1,1,1,1,1,1,1],[3,2,2,2,1,1,1,1,1,1],[3,2,2,2,2,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 15 X true)).sum = (7780300184616960 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 15 X false)).sum = (7780300184616960 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[3,2,2,2,2,2,1,1],[3,2,2,2,2,2,2],[3,3,1,1,1,1,1,1,1,1,1],[3,3,2,1,1,1,1,1,1,1],[3,3,2,2,1,1,1,1,1],[3,3,2,2,2,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 15 X true)).sum = (9289899114496000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 15 X false)).sum = (9276463919923200 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel

def rows9 : List (List ℕ) := [[3,3,2,2,2,2,1],[3,3,3,1,1,1,1,1,1],[3,3,3,2,1,1,1,1],[3,3,3,2,2,1,1],[3,3,3,2,2,2],[3,3,3,3,1,1,1],[3,3,3,3,2,1],[3,3,3,3,3]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 15 X true)).sum = (255576614092800 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 15 X false)).sum = (260260563763200 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[4,1,1,1,1,1,1,1,1,1,1,1],[4,2,1,1,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1,1,1],[4,2,2,2,1,1,1,1,1]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[4,2,2,2,2,1,1,1],[4,2,2,2,2,2,1],[4,3,1,1,1,1,1,1,1,1],[4,3,2,1,1,1,1,1,1],[4,3,2,2,1,1,1,1],[4,3,2,2,2,1,1],[4,3,2,2,2,2],[4,3,3,1,1,1,1,1],[4,3,3,2,1,1,1],[4,3,3,2,2,1],[4,3,3,3,1,1],[4,3,3,3,2]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1],[4,4,2,2,1,1,1],[4,4,2,2,2,1],[4,4,3,1,1,1,1],[4,4,3,2,1,1],[4,4,3,2,2],[4,4,3,3,1],[4,4,4,1,1,1],[4,4,4,2,1],[4,4,4,3],[5,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 15 X true)).sum = (79398851051520000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 15 X false)).sum = (79089304168562688 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1],[5,2,2,1,1,1,1,1,1],[5,2,2,2,1,1,1,1],[5,2,2,2,2,1,1],[5,2,2,2,2,2],[5,3,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1],[5,3,2,2,1,1,1],[5,3,2,2,2,1],[5,3,3,1,1,1,1],[5,3,3,2,1,1],[5,3,3,2,2]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 15 X true)).sum = (766053080432640 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 15 X false)).sum = (755850729553920 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[5,3,3,3,1],[5,4,1,1,1,1,1,1],[5,4,2,1,1,1,1],[5,4,2,2,1,1],[5,4,2,2,2],[5,4,3,1,1,1],[5,4,3,2,1],[5,4,3,3],[5,4,4,1,1],[5,4,4,2],[5,5,1,1,1,1,1],[5,5,2,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 15 X true)).sum = (13118072647680 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 15 X false)).sum = (16740556664832 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[5,5,2,2,1],[5,5,3,1,1],[5,5,3,2],[5,5,4,1],[5,5,5],[6,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1],[6,2,2,2,1,1,1],[6,2,2,2,2,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 15 X true)).sum = (106229161758720 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 15 X false)).sum = (108851484758016 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[6,3,1,1,1,1,1,1],[6,3,2,1,1,1,1],[6,3,2,2,1,1],[6,3,2,2,2],[6,3,3,1,1,1],[6,3,3,2,1],[6,3,3,3],[6,4,1,1,1,1,1],[6,4,2,1,1,1],[6,4,2,2,1],[6,4,3,1,1],[6,4,3,2]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 15 X true)).sum = (18270847795200 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 15 X false)).sum = (18270847795200 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[6,4,4,1],[6,5,1,1,1,1],[6,5,2,1,1],[6,5,2,2],[6,5,3,1],[6,5,4],[6,6,1,1,1],[6,6,2,1],[6,6,3],[7,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1],[7,2,2,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 15 X true)).sum = (1269217473638400 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 15 X false)).sum = (1308083572224000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[7,2,2,2,1,1],[7,2,2,2,2],[7,3,1,1,1,1,1],[7,3,2,1,1,1],[7,3,2,2,1],[7,3,3,1,1],[7,3,3,2],[7,4,1,1,1,1],[7,4,2,1,1],[7,4,2,2],[7,4,3,1],[7,4,4]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 15 X true)).sum = (44469231206400 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 15 X false)).sum = (44203544985600 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[7,5,1,1,1],[7,5,2,1],[7,5,3],[7,6,1,1],[7,6,2],[7,7,1],[8,1,1,1,1,1,1,1],[8,2,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 15 X true)).sum = (1298778624000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 15 X false)).sum = (1127980339200 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel

def rows20 : List (List ℕ) := [[8,2,2,1,1,1],[8,2,2,2,1],[8,3,1,1,1,1],[8,3,2,1,1],[8,3,2,2],[8,3,3,1],[8,4,1,1,1],[8,4,2,1],[8,4,3],[8,5,1,1],[8,5,2],[8,6,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[8,7],[9,1,1,1,1,1,1],[9,2,1,1,1,1],[9,2,2,1,1],[9,2,2,2]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 15 X true)).sum = (18804680294400 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 15 X false)).sum = (15498362880000 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[9,3,1,1,1],[9,3,2,1],[9,3,3],[9,4,1,1],[9,4,2],[9,5,1],[9,6]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 15 X true)).sum = (374543769600 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 15 X false)).sum = (774918144000 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[10,1,1,1,1,1],[10,2,1,1,1],[10,2,2,1],[10,3,1,1],[10,3,2],[10,4,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 15 X true)).sum = (7950660157440 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 15 X false)).sum = (7950660157440 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[10,5],[11,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 15 X true)).sum = (941525544960 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 15 X false)).sum = (941525544960 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[11,2,1,1],[11,2,2],[11,3,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[11,4]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[12,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[12,2,1]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[12,3]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[13,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 15 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 15 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[13,2],[14,1],[15]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 15 X true)).sum = (373621248000 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 15 X false)).sum = (373621248000 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

theorem cover : quickPartitionRows 15 15 = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 := by decide +kernel

theorem source_all : (quickPartitionRows 15 15).all sourceCheck = true := by
  rw [cover]
  simp only [List.all_append,src0,src1,src2,src3,src4,src5,src6,src7,src8,src9,src10,src11,src12,src13,src14,src15,src16,src17,src18,src19,src20,src21,src22,src23,src24,src25,src26,src27,src28,src29,src30,src31,Bool.and_true]

theorem target_all : (quickPartitionRows 15 15).all targetCheck = true := by
  rw [cover]
  simp only [List.all_append,trg0,trg1,trg2,trg3,trg4,trg5,trg6,trg7,trg8,trg9,trg10,trg11,trg12,trg13,trg14,trg15,trg16,trg17,trg18,trg19,trg20,trg21,trg22,trg23,trg24,trg25,trg26,trg27,trg28,trg29,trg30,trg31,Bool.and_true]

theorem energy_all (p : Bool) : energy (quickClassCatalogue 15) (classSize 15) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,U]
    decide +kernel
  · simp only [List.map_append,List.sum_append,pos0,pos1,pos2,pos3,pos4,pos5,pos6,pos7,pos8,pos9,pos10,pos11,pos12,pos13,pos14,pos15,pos16,pos17,pos18,pos19,pos20,pos21,pos22,pos23,pos24,pos25,pos26,pos27,pos28,pos29,pos30,pos31,U]
    decide +kernel

theorem degree_15_optimal (a : Tableau 15 (finiteSource 5)) : OptimalSplitSource a := by
  apply complete_row_prefix_certificate a (by decide) (finiteSource_self_conjugate 5)
    (N:=15) (by decide) (compactChar 5) (compactChar_correct 5) X U
    order limit _ energy_all order_valid target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [source_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)

#print axioms degree_15_optimal
end
end KiwiLean.S0047.FiniteAtlas15
