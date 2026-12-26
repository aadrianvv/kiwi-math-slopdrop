import KiwiLean.S0047.FinitePrefixBands54

/-! Further distributions of the two lower staircases. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.FiftySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def reserve21 := test 6 [4,3,3,2,1,1] [6,4] [3,3,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve22 := test 5 [5,4,2,2,2] [5,5] [4,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve23 := test 5 [4,3,3,3,2] [5,3,2] [4,3,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve24 := test 7 [4,2,2,2,1,1,1] [7,2,1] [4,2,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve25 := test 7 [7,2,2,1,1] [7,2,1] [7,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve26 := test 5 [5,4,3,3] [5,5] [4,3,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve27 := test 5 [3,3,2,2,2,2,1] [5,3,2] [3,2,2,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve28 := test 5 [4,4,4,1,1,1] [5,4,1] [4,4,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve29 := test 7 [4,3,3,3] [7,3] [4,3,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve30 := test 6 [5,5,2,2] [6,2,2] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve31 := test 5 [5,3,2,1,1,1,1,1] [5,5] [3,2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve32 := test 6 [6,3,3,1,1] [6,3,1] [6,3,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve33 := test 5 [3,3,3,3,2,1] [5,3,2] [3,3,3,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve34 := test 8 [4,2,2,2,2] [8,2] [4,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve35 := test 5 [4,4,2,2,2,1] [5,4,1] [4,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve36 := test 6 [6,2,2,2,2] [6,2,2] [6,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve37 := test 5 [5,4,4,1,1] [5,5] [4,4,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve38 := test 5 [4,4,3,2,2] [5,3,2] [4,4,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve39 := test 5 [4,4,3,3,1] [5,4,1] [4,3,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve40 := test 5 [4,4,4,2,1] [5,4,1] [4,4,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve41 := test 6 [6,4,2,2] [6,4] [6,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve42 := test 5 [4,3,3,2,1,1,1] [5,4,1] [3,3,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve43 := test 7 [3,3,3,2,2] [7,3] [3,3,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve44 := test 7 [3,3,3,3,1] [7,3] [3,3,3,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve45 := test 7 [7,1,1,1,1,1,1] [7,1,1,1] [7,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

#print axioms reserve45
end
end KiwiLean.S0047.FiniteCore.Prefix.FiftySix
