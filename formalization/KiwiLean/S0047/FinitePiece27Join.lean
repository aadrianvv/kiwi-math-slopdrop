import KiwiLean.S0047.FinitePiece27Low

namespace KiwiLean.S0047.FiniteCore.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 (part86421y777 : Both (rowsShape [8,6,4,2,1]) (columnShape [7,7,7])) : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,6]) := by
  have P1 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,6]) part86421y777
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P1

theorem compact1 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,5,1]) := by
  have P1 := pair (v:=[8,3,2,2]) (y:=[7,7,1]) part4211y71
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,5,1]) P1
    part6411y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact2 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,4,2]) := by
  have P1 := single (v:=[8,4,2,2]) (y:=[7,7,2]) part4111y7
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,4,2]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact3 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,6,5,2]) := by
  have P1 := single (v:=[8,4,2,2]) (y:=[7,7,2]) part4111y7
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,6,5,2]) part6311y65
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact4 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,3,3]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,7,3]) part4321y73
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,3,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact5 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,6,4,3]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,7,3]) part4321y73
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,6,4,3]) P1
    part6211y64 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact6 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,5,3]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,7,3]) part4321y73
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,5,3]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,4,4]) := by
  have P1 := pair (v:=[8,6,4,2,2]) (y:=[7,7,4,4]) part52211y74
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,4,4]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact8 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,5,4]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[8,5,5,5]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact9 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,6,5,5,4]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,5,5]) part4321y55
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,6,5,5,4]) P1
    part6211y64 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact10 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,5]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,5,5]) part4321y55
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,5]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact11 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,4,1,1]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[7,7,1]) part4111y7
    part332y71 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,4,1]) part6221y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,4,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact12 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,3,2,1]) := by
  have P1 := pair (v:=[7,4,3,2]) (y:=[7,7,2]) part432y72
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,3,2]) P1
    part6211y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,3,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact13 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,5,2,1]) := by
  have P1 := pair (v:=[8,4,3,1]) (y:=[7,7,2]) part3321y72
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,5,5,2]) P1
    part622y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,5,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact14 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,4,3,1]) := by
  have P1 := pair (v:=[7,4,3,2]) (y:=[7,5,4]) part432y54
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,5,4,3]) P1
    part6211y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,4,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact15 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,5,3,1]) := by
  have P1 := single (v:=[8,6,2,2]) (y:=[8,5,5]) part4211y8
    part4222y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[8,5,5,5,3]) part431y53
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,5,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact16 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [10,4,4,4,4,1]) := by
  have P1 := single (v:=[7,6,3,2]) (y:=[10,4,4]) part422y44
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[10,4,4,4,4]) part4211y44
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[10,4,4,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact17 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [9,5,4,4,4,1]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[9,5,4]) part32211y54
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[9,5,4,4,4]) P1
    part3221y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[9,5,4,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact18 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,6,4,4,4,1]) := by
  have P1 := pair (v:=[5,4,2,1,1]) (y:=[4,4,4,1]) part531y441
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,2,1]) (y:=[8,4,4,4,1]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,6,4,4,4,1]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact19 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,4,4,4,1]) := by
  have P1 := pair (v:=[8,6,4,3,1]) (y:=[7,7,4,4]) part542y74
    part43211y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,4,4,4]) P1
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,4,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact20 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,4,4,1]) := by
  have P1 := single (v:=[5,3,1]) (y:=[5,4]) part22y4
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[5,4,2,1,1]) (y:=[5,4,4]) part22y4
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := single (v:=[8,6,4,2,1]) (y:=[8,5,4,4]) part332y8
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,4,4,1]) part321y51
    P3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact21 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,4,1]) := by
  have P1 := pair (v:=[8,4,3,1]) (y:=[7,5,4]) part3321y54
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,5,5,5,4]) P1
    part622y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact22 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,2,2,2]) := by
  have P1 := single (v:=[8,6,2,2]) (y:=[7,7,2,2]) part4221y72
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,2,2,2]) part4311y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact23 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,6,3,2,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,7,2,2]) part3321y72
    (relax part3321y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[7,7,6,2,2]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,6,3,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact24 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,4,2,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,7,2,2]) part3321y72
    (relax part3321y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,7,5,2,2]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,4,2,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact25 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,5,2,2]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[8,5,5,5]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,5,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact26 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,6,5,5,2,2]) := by
  have P1 := single (v:=[8,6,2,2,1]) (y:=[7,5,5,2]) (relax part5211y72)
    part4222y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,6,5,5,2,2]) part431y62
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact27 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,3,3,2]) := by
  have P1 := single (v:=[6,4,3,2]) (y:=[7,5,3]) part311y5
    part442y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[7,7,5,3,2]) part5211y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,3,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact28 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,4,3,2]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,5,4,3,1,1]) (y:=[8,5,5,2]) part421y52
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,1]) (y:=[8,5,5,4,2]) P2
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,4,3,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact29 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,3,2]) := by
  have P1 := single (v:=[6,4,3,2]) (y:=[5,5,5]) part311y5
    part442y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[7,5,5,5,2]) part5211y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact30 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [9,4,4,4,4,2]) := by
  have P1 := pair (v:=[8,6,4,1]) (y:=[9,4,4,2]) part42211y442
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[9,4,4,4,4,2]) P1
    part3221y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact31 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,4,4,4,2]) := by
  have P1 := pair (v:=[6,4,3,2]) (y:=[5,4,4,2]) part421y52
    part431y44 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[8,5,4,4,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,4,4,4,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,4,4,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,5,4,2]) part32211y54
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,5,5,4,2]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,4,4,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact33 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,3,3,3]) := by
  have P1 := pair (v:=[6,5,3,2]) (y:=[5,5,3,3]) part431y53
    part422y53 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[8,5,5,3,3]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,4,4,4,4,4]) := by
  have P1 := pair (v:=[6,4,4,3,1,1]) (y:=[7,4,4,4]) part6311y74
    part44y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,4,4,4,4]) P1
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,4,4,4,4,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact35 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,3,1,1,1]) := by
  have P1 := pair (v:=[7,4,3,2]) (y:=[7,7,1,1]) part432y711
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,3,1,1]) P1
    part6211y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,3,1,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact36 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,2,2,1,1]) := by
  have P1 := single (v:=[7,6,3,2]) (y:=[7,7,2,2]) (relax part432y72)
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,2,2,1]) part4211y71
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,2,2,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact37 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,2,2,1]) := by
  have P1 := pair (v:=[8,6,4,1]) (y:=[7,5,5,2]) part432y72
    part33211y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,5,5,5,2,2]) P1
    part322y52 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,2,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact38 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,4,2,2,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,5,4,2]) part32211y54
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,5,5,4,2]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,4,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

#print axioms compact0
end
end KiwiLean.S0047.FiniteCore.Pieces.TwentySeven
