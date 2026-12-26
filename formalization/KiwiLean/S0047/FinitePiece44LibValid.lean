import KiwiLean.S0047.FinitePiece44Library
import KiwiLean.S0047.FinitePiece44x18x0
import KiwiLean.S0047.FinitePiece44x16x0
import KiwiLean.S0047.FinitePiece44x15x0
import KiwiLean.S0047.FinitePiece44x14x0
import KiwiLean.S0047.FinitePiece44x14x1
import KiwiLean.S0047.FinitePiece44x14x2
import KiwiLean.S0047.FinitePiece44x14x3
import KiwiLean.S0047.FinitePiece44x13x0
import KiwiLean.S0047.FinitePiece44x13x1
import KiwiLean.S0047.FinitePiece44x12x0
import KiwiLean.S0047.FinitePiece44x12x1
import KiwiLean.S0047.FinitePiece44x12x2
import KiwiLean.S0047.FinitePiece44x12x3
import KiwiLean.S0047.FinitePiece44x11x0
import KiwiLean.S0047.FinitePiece44x11x1
import KiwiLean.S0047.FinitePiece44x11x2
import KiwiLean.S0047.FinitePiece44x10x0
import KiwiLean.S0047.FinitePiece44x10x1
import KiwiLean.S0047.FinitePiece44x10x2
import KiwiLean.S0047.FinitePiece44x10x3
import KiwiLean.S0047.FinitePiece44x10x4

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem library_ok : ∀ a ∈ library, Tile.Valid a := by
  unfold library
  simp only [List.forall_mem_cons]
  exact ⟨part1y1,part21y3,part211y22,part22y22,part22y4,part31y22,
    part311y5,part3111y42,part321y42,part321y6,part411y42,part3211y43,
    part3211y52,part322y52,part331y52,part4111y52,part4111y7,part421y43,
    part421y52,part2222y44,part32111y44,part3221y44,part3221y62,part3311y44,
    part3311y62,part332y44,part332y62,part332y8,part4211y44,part4211y53,
    part4211y62,part4211y71,part4211y8,part422y44,part422y62,part431y44,
    part431y62,part44y44,part5111y44,part5111y62,part521y44,part32211y54,
    part3222y54,part33111y54,part3321y54,part3321y72,part333y72,part333y9,
    part42111y54,part42111y72,part4221y54,part4221y72,part4311y54,part4311y72,
    part4311y81,part432y54,part432y72,part441y54,part51111y54,part51111y9,
    part5211y54,part5211y63,part5211y72,part522y54,part531y54,part32221y442,
    part32221y55,part33211y55,part33211y64,part3322y55,part3322y64,part3322y73,
    part3331y442,part3331y55,part3331y64,part3331y82,part42211y55,part42211y64,
    part42211y73,part42211y82,part4222y55,part4222y64,part4222y73,part43111y442,
    part43111y55,part43111y622,part43111y64,part43111y82,part4321y55,part4321y64,
    part4321y73,part4321y82,part4321ya,part433y442,part433y55,part433y64,
    part433y82,part4411y442,part4411y55,part4411y64,part442y442,part442y55,
    part442y64,part442y73,part52111y55,part52111y64,part52111y73,part52111y82,
    part52111y91,part52111ya,part5221y55,part5221y64,part5221y82,part5311y55,
    part5311y64,part5311y73,part5311y82,part532y442,part532y55,part532y64,
    part532y73,part541y442,part541y55,part541y64,part6211y55,part6211y64,
    part6211y73,part622y442,part622y55,part631y442,part332111y722,part422111y65,
    part422111y74,part43211y92,part4322y92,part4421y92,part521111y92,part52211y92,
    part5321y92,part62111y74,part62111y83,part62111y92,part6311y74,part43221ya2,
    part43311ya2,part44211y66,part44211ya2,part444y66,part522111ya2,part53211ya2,
    part5322ya2,part5421y66,part5421y93,part5421ya2,part543y84,part621111ya2,
    part63111y75,part63111y84,part6321y75,part6321y84,part711111y75,part711111ya2,
    part532111y85,part532111y94,part532111ya3,part6211111y76,part6211111y85,part6211111y94,
    part6211111ya3,part63211y94,part6421y85,part443111y77,part44411ya4,part532211y77,
    part532211y86,part532211y95,part5522y77,part5522y95,part554y77,part63221y77,
    part63221y95,part64211y77,part64211y86,part64211y95,part644y77,part653y77,
    part7211111y77,part7211111y86,part7211111y95,part7211111ya4,part532221y87,part532221y96,
    part6321111y87,part632211y87,part632211y96,part632221y88,part632221y97,part7321111y88,
    part65421y99,part743211y99,by simp⟩

#print axioms library_ok
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
