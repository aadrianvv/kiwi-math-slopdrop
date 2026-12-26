import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows60 : List (List ℕ) := [[6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,2,1,1,1,1,1,1,1],[6,4,3,2,2,2,2,1,1,1,1,1],[6,4,3,2,2,2,2,2,1,1,1],[6,4,3,2,2,2,2,2,2,1],[6,4,3,3,1,1,1,1,1,1,1,1,1,1]]
theorem norm60 : (rows60.map (sourceTerm 26 X)).sum = (2128411988391764275200000 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 26 X true)).sum = (27999118117986510684816506880000 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 26 X false)).sum = (28573957688300796172063703040000 : ℤ) := by decide +kernel
def rows61 : List (List ℕ) := [[6,4,3,3,2,1,1,1,1,1,1,1,1],[6,4,3,3,2,2,1,1,1,1,1,1],[6,4,3,3,2,2,2,1,1,1,1],[6,4,3,3,2,2,2,2,1,1],[6,4,3,3,2,2,2,2,2],[6,4,3,3,3,1,1,1,1,1,1,1],[6,4,3,3,3,2,1,1,1,1,1],[6,4,3,3,3,2,2,1,1,1]]
theorem norm61 : (rows61.map (sourceTerm 26 X)).sum = (1163041540093123891200000 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 26 X true)).sum = (15111251474812125618585600000 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 26 X false)).sum = (6067440459047994240614400000 : ℤ) := by decide +kernel
def rows62 : List (List ℕ) := [[6,4,3,3,3,2,2,2,1],[6,4,3,3,3,3,1,1,1,1],[6,4,3,3,3,3,2,1,1],[6,4,3,3,3,3,2,2],[6,4,3,3,3,3,3,1],[6,4,4,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,2,1,1,1,1,1,1,1,1]]
theorem norm62 : (rows62.map (sourceTerm 26 X)).sum = (96021776458715627520000 : ℤ) := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 26 X true)).sum = (119431515414800587839160320000 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 26 X false)).sum = (81130349220948098333982720000 : ℤ) := by decide +kernel
def rows63 : List (List ℕ) := [[6,4,4,2,2,2,1,1,1,1,1,1],[6,4,4,2,2,2,2,1,1,1,1],[6,4,4,2,2,2,2,2,1,1],[6,4,4,2,2,2,2,2,2],[6,4,4,3,1,1,1,1,1,1,1,1,1],[6,4,4,3,2,1,1,1,1,1,1,1],[6,4,4,3,2,2,1,1,1,1,1],[6,4,4,3,2,2,2,1,1,1]]
theorem norm63 : (rows63.map (sourceTerm 26 X)).sum = (2538353442496602931200000 : ℤ) := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 26 X true)).sum = (6447075479375886701624678400000 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 26 X false)).sum = (5843572853026271459723827200000 : ℤ) := by decide +kernel
def rows64 : List (List ℕ) := [[6,4,4,3,2,2,2,2,1],[6,4,4,3,3,1,1,1,1,1,1],[6,4,4,3,3,2,1,1,1,1],[6,4,4,3,3,2,2,1,1],[6,4,4,3,3,2,2,2],[6,4,4,3,3,3,1,1,1],[6,4,4,3,3,3,2,1],[6,4,4,3,3,3,3]]
theorem norm64 : (rows64.map (sourceTerm 26 X)).sum = (1322522152614254592000000 : ℤ) := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 26 X true)).sum = (37442902940077992592435200000 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 26 X false)).sum = (36300243800219276624947200000 : ℤ) := by decide +kernel
def rows65 : List (List ℕ) := [[6,4,4,4,1,1,1,1,1,1,1,1],[6,4,4,4,2,1,1,1,1,1,1],[6,4,4,4,2,2,1,1,1,1],[6,4,4,4,2,2,2,1,1],[6,4,4,4,2,2,2,2],[6,4,4,4,3,1,1,1,1,1],[6,4,4,4,3,2,1,1,1],[6,4,4,4,3,2,2,1]]
theorem norm65 : (rows65.map (sourceTerm 26 X)).sum = (920208691062691430400000 : ℤ) := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 26 X true)).sum = (294306714839158255000166400000 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 26 X false)).sum = (274747078974517881674342400000 : ℤ) := by decide +kernel
def rows66 : List (List ℕ) := [[6,4,4,4,3,3,1,1],[6,4,4,4,3,3,2],[6,4,4,4,4,1,1,1,1],[6,4,4,4,4,2,1,1],[6,4,4,4,4,2,2],[6,4,4,4,4,3,1],[6,4,4,4,4,4],[6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm66 : (rows66.map (sourceTerm 26 X)).sum = (700158786678134784000000 : ℤ) := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 26 X true)).sum = (96704467341598375459200000000 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 26 X false)).sum = (97712695994414889548160000000 : ℤ) := by decide +kernel
def rows67 : List (List ℕ) := [[6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,2,1,1,1,1,1,1,1],[6,5,2,2,2,2,2,1,1,1,1,1],[6,5,2,2,2,2,2,2,1,1,1],[6,5,2,2,2,2,2,2,2,1],[6,5,3,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm67 : (rows67.map (sourceTerm 26 X)).sum = (2213476345899014676480000 : ℤ) := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 26 X true)).sum = (552878716057058643197678853120000 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 26 X false)).sum = (551958352592433832895198469120000 : ℤ) := by decide +kernel
def rows68 : List (List ℕ) := [[6,5,3,2,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1,1,1,1,1],[6,5,3,2,2,2,1,1,1,1,1,1],[6,5,3,2,2,2,2,1,1,1,1],[6,5,3,2,2,2,2,2,1,1],[6,5,3,2,2,2,2,2,2],[6,5,3,3,1,1,1,1,1,1,1,1,1],[6,5,3,3,2,1,1,1,1,1,1,1]]
theorem norm68 : (rows68.map (sourceTerm 26 X)).sum = (1705720167926351216640000 : ℤ) := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 26 X true)).sum = (1040510672781583915991439360000 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 26 X false)).sum = (960321062847157779852564480000 : ℤ) := by decide +kernel
def rows69 : List (List ℕ) := [[6,5,3,3,2,2,1,1,1,1,1],[6,5,3,3,2,2,2,1,1,1],[6,5,3,3,2,2,2,2,1],[6,5,3,3,3,1,1,1,1,1,1],[6,5,3,3,3,2,1,1,1,1],[6,5,3,3,3,2,2,1,1],[6,5,3,3,3,2,2,2],[6,5,3,3,3,3,1,1,1]]
theorem norm69 : (rows69.map (sourceTerm 26 X)).sum = (3360762176055046963200000 : ℤ) := by decide +kernel
theorem pos69 : (rows69.map (finiteEnergyTerm 26 X true)).sum = (9645555483386787536732160000 : ℤ) := by decide +kernel
theorem neg69 : (rows69.map (finiteEnergyTerm 26 X false)).sum = (5290007703219446672424960000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
