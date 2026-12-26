import KiwiLean.S0047.FiniteTwistScheme

namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def table34 : Scheme := ⟨24,
  ⟨[9,7],[5,4,3],[2,2,1,1],[2,1],[16],[3,2,2,2,3],2,5,6,9⟩,
  ⟨[9,7],[5,4,3],[2,2,1,1],[2,1],[9,7],[3,2,2,2,3],2,5,6,9⟩⟩

theorem valid34 : table34.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=9) (y:=7) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=9) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table35 : Scheme := ⟨25,
  ⟨[10,7],[5,3,3],[2,2,1,1,1],[2,1,1],[17],[5,6],2,5,6,10⟩,
  ⟨[10,7],[5,3,3],[2,2,1,1,1],[2,1,1],[10,7],[5,6],2,5,6,10⟩⟩

theorem valid35 : table35.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=7) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table37 : Scheme := ⟨27,
  ⟨[10,7],[6,3,3,3],[2,1,1,1],[1,1],[17],[6,9],2,6,6,10⟩,
  ⟨[10,7],[6,3,3,3],[2,1,1,1],[1,1],[10,7],[6,9],2,6,6,10⟩⟩

theorem valid37 : table37.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=7) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table38 : Scheme := ⟨28,
  ⟨[9,7],[6,5,4,3],[2,1,1],[1],[16],[3,3,3,2,2,2,2,1],2,6,6,9⟩,
  ⟨[9,7],[6,5,4,3],[2,1,1],[1],[9,7],[3,3,3,2,2,2,2,1],2,6,6,9⟩⟩

theorem valid38 : table38.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=9) (y:=7) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=9) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table39 : Scheme := ⟨29,
  ⟨[9,7],[6,5,5,3],[2,1,1],[1],[16],[6,10,3],2,6,6,9⟩,
  ⟨[9,7],[6,5,5,3],[2,1,1],[1],[9,7],[6,10,3],2,6,6,9⟩⟩

theorem valid39 : table39.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=9) (y:=7) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=5) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=9) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=5) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table40 : Scheme := ⟨30,
  ⟨[10,7],[6,5,4,3],[2,1,1,1],[1,1],[17],[3,3,3,2,2,2,2,1],2,6,6,10⟩,
  ⟨[10,7],[6,5,4,3],[2,1,1,1],[1,1],[10,7],[3,3,3,2,2,2,2,1],2,6,6,10⟩⟩

theorem valid40 : table40.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=7) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table41 : Scheme := ⟨31,
  ⟨[10,7],[6,5,5,3],[2,1,1,1],[1,1],[17],[6,10,3],2,6,6,10⟩,
  ⟨[10,7],[6,5,5,3],[2,1,1,1],[1,1],[10,7],[6,10,3],2,6,6,10⟩⟩

theorem valid41 : table41.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=7) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=5) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=5) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table42 : Scheme := ⟨32,
  ⟨[10,8],[6,5,4,3],[2,2,1,1],[2,1],[18],[3,3,3,2,2,2,2,1],2,6,7,10⟩,
  ⟨[10,8],[6,5,4,3],[2,2,1,1],[2,1],[10,8],[3,3,3,2,2,2,2,1],2,6,7,10⟩⟩

theorem valid42 : table42.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=8) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

#print axioms valid42
end
end KiwiLean.S0047.FiniteCore.Twist
