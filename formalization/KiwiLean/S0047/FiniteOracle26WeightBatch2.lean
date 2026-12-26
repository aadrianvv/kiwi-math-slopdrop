import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows20 : List (List ℕ) := [[4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,2,1,1,1,1,1,1],[4,4,4,2,2,2,2,2,1,1,1,1],[4,4,4,2,2,2,2,2,2,1,1],[4,4,4,2,2,2,2,2,2,2],[4,4,4,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm20 : (rows20.map (sourceTerm 26 X)).sum = (398312554199116677120000 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 26 X true)).sum = (140056999338040208096781588480000 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 26 X false)).sum = (136638521672881709127066900480000 : ℤ) := by decide +kernel
def rows21 : List (List ℕ) := [[4,4,4,3,2,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,2,1,1,1,1,1,1,1],[4,4,4,3,2,2,2,1,1,1,1,1],[4,4,4,3,2,2,2,2,1,1,1],[4,4,4,3,2,2,2,2,2,1],[4,4,4,3,3,1,1,1,1,1,1,1,1],[4,4,4,3,3,2,1,1,1,1,1,1],[4,4,4,3,3,2,2,1,1,1,1]]
theorem norm21 : (rows21.map (sourceTerm 26 X)).sum = (381197561635873382400000 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 26 X true)).sum = (351675990426000495538483200000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 26 X false)).sum = (391680262861642404557107200000 : ℤ) := by decide +kernel
def rows22 : List (List ℕ) := [[4,4,4,3,3,2,2,2,1,1],[4,4,4,3,3,2,2,2,2],[4,4,4,3,3,3,1,1,1,1,1],[4,4,4,3,3,3,2,1,1,1],[4,4,4,3,3,3,2,2,1],[4,4,4,3,3,3,3,1,1],[4,4,4,3,3,3,3,2],[4,4,4,4,1,1,1,1,1,1,1,1,1,1]]
theorem norm22 : (rows22.map (sourceTerm 26 X)).sum = (947548224637742407680000 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 26 X true)).sum = (962272404051993957346744320000 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 26 X false)).sum = (1014922104302072323072235520000 : ℤ) := by decide +kernel
def rows23 : List (List ℕ) := [[4,4,4,4,2,1,1,1,1,1,1,1,1],[4,4,4,4,2,2,1,1,1,1,1,1],[4,4,4,4,2,2,2,1,1,1,1],[4,4,4,4,2,2,2,2,1,1],[4,4,4,4,2,2,2,2,2],[4,4,4,4,3,1,1,1,1,1,1,1],[4,4,4,4,3,2,1,1,1,1,1],[4,4,4,4,3,2,2,1,1,1]]
theorem norm23 : (rows23.map (sourceTerm 26 X)).sum = (805182604679855001600000 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 26 X true)).sum = (2657380716017559727369574400000 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 26 X false)).sum = (2892986948369898794724710400000 : ℤ) := by decide +kernel
def rows24 : List (List ℕ) := [[4,4,4,4,3,2,2,2,1],[4,4,4,4,3,3,1,1,1,1],[4,4,4,4,3,3,2,1,1],[4,4,4,4,3,3,2,2],[4,4,4,4,3,3,3,1],[4,4,4,4,4,1,1,1,1,1,1],[4,4,4,4,4,2,1,1,1,1],[4,4,4,4,4,2,2,1,1]]
theorem norm24 : (rows24.map (sourceTerm 26 X)).sum = (408425958895578624000000 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 26 X true)).sum = (3028928483097570089836800000000 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 26 X false)).sum = (3027458149645546006790400000000 : ℤ) := by decide +kernel
def rows25 : List (List ℕ) := [[4,4,4,4,4,2,2,2],[4,4,4,4,4,3,1,1,1],[4,4,4,4,4,3,2,1],[4,4,4,4,4,3,3],[4,4,4,4,4,4,1,1],[4,4,4,4,4,4,2],[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm25 : (rows25.map (sourceTerm 26 X)).sum = (648652896912940920000000 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 26 X true)).sum = (266513746571705874234162033622878120000000 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 26 X false)).sum = (266513744908576711524701251206798120000000 : ℤ) := by decide +kernel
def rows26 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,2,1,1,1]]
theorem norm26 : (rows26.map (sourceTerm 26 X)).sum = (2560645794142045209600000 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 26 X true)).sum = (744826160608472250557775686160000000 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 26 X false)).sum = (738260731369082694333536735760000000 : ℤ) := by decide +kernel
def rows27 : List (List ℕ) := [[5,2,2,2,2,2,2,2,2,2,2,1],[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem norm27 : (rows27.map (sourceTerm 26 X)).sum = (3163609060607927131200000 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 26 X true)).sum = (36415911355906220757320469768000000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 26 X false)).sum = (34198111562392782093112071048000000 : ℤ) := by decide +kernel
def rows28 : List (List ℕ) := [[5,3,2,2,2,2,2,2,2,1,1,1,1],[5,3,2,2,2,2,2,2,2,2,1,1],[5,3,2,2,2,2,2,2,2,2,2],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1,1,1,1]]
theorem norm28 : (rows28.map (sourceTerm 26 X)).sum = (1145577643616799993600000 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 26 X true)).sum = (404835228632894826669110208000000 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 26 X false)).sum = (402163735552727380996091328000000 : ℤ) := by decide +kernel
def rows29 : List (List ℕ) := [[5,3,3,2,2,2,2,2,1,1,1,1,1],[5,3,3,2,2,2,2,2,2,1,1,1],[5,3,3,2,2,2,2,2,2,2,1],[5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1,1,1,1],[5,3,3,3,2,2,2,2,1,1,1,1]]
theorem norm29 : (rows29.map (sourceTerm 26 X)).sum = (1945322486335711042560000 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 26 X true)).sum = (317083545029056468014054743040000 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 26 X false)).sum = (316858511446258272560955325440000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
