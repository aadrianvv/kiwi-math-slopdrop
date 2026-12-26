import KiwiLean.S0047.FinitePrefixCover
import KiwiLean.S0047.FinitePrefix46Book
import KiwiLean.S0047.FinitePrefix48Rule
import KiwiLean.S0047.FiniteRoutes48

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def additions : List Tile := [
  ⟨[3,2,2],[4,3],false⟩,
  ⟨[4,1,1,1,1],[4,4],false⟩,
  ⟨[5,2,1],[5,3],false⟩,
  ⟨[5,2,1],[6,1,1],false⟩,
  ⟨[4,3,2],[6,3],false⟩,
  ⟨[3,3,1,1,1,1],[5,5],false⟩,
  ⟨[4,2,1,1,1,1],[5,5],false⟩,
  ⟨[4,2,2,1,1],[4,4,2],false⟩,
  ⟨[4,3,2,1],[4,4,2],false⟩,
  ⟨[6,1,1,1,1],[5,5],false⟩,
  ⟨[5,4,3,2],[8,6],true⟩,
  ⟨[6,3,3,1,1],[7,7],true⟩,
  ⟨[6,3,3,1,1],[8,6],true⟩,
  ⟨[6,3,3,2],[9,5],true⟩,
  ⟨[6,4,3,1],[10,4],true⟩,
  ⟨[4,4,2,2,2,2],[9,7],false⟩,
  ⟨[4,4,3,2,2,1],[8,8],true⟩,
  ⟨[4,4,3,2,2,1],[9,7],true⟩,
  ⟨[4,4,4,3,1],[8,8],false⟩,
  ⟨[4,4,4,3,1],[9,7],true⟩,
  ⟨[5,3,3,2,2,1],[9,7],false⟩,
  ⟨[6,5,3,2],[8,8],true⟩,
  ⟨[6,5,2,2,1,1,1],[9,9],true⟩,
  ⟨[6,5,2,2,1,1,1],[10,8],true⟩]

def book : Book := ⟨table48, FortySix.book.library++additions,routeTable48⟩

end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
