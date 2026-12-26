import KiwiLean.S0047.FiniteTwistScheme

namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def table43 : Scheme := ⟨33,
  ⟨[10,8],[6,5,5,3],[2,2,1,1],[2,1],[18],[6,10,3],2,6,7,10⟩,
  ⟨[10,8],[6,5,5,3],[2,2,1,1],[2,1],[10,8],[6,10,3],2,6,7,10⟩⟩

theorem valid43 : table43.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=8) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=5) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=6) (b:=1) (by decide) (by decide)).stack (rectangle (h:=5) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table44 : Scheme := ⟨34,
  ⟨[11,8],[6,5,4,3],[2,2,1,1,1],[2,1,1],[19],[3,3,3,2,2,2,2,1],2,6,7,11⟩,
  ⟨[11,8],[6,5,4,3],[2,2,1,1,1],[2,1,1],[11,8],[3,3,3,2,2,2,2,1],2,6,7,11⟩⟩

theorem valid44 : table44.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=11) (y:=8) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=11) (b:=1) (by decide) (by decide)).stack (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=5) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table46 : Scheme := ⟨36,
  ⟨[11,8],[7,5,4,3,3],[2,1,1,1],[1,1],[19],[7,3,2,2,2,6],2,7,7,11⟩,
  ⟨[11,8],[7,5,4,3,3],[2,1,1,1],[1,1],[11,8],[7,3,2,2,2,6],2,7,7,11⟩⟩

theorem valid46 : table46.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=11) (y:=8) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=7) (b:=1) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=11) (b:=1) (by decide) (by decide)).stack (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=7) (b:=1) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table47 : Scheme := ⟨37,
  ⟨[10,8],[7,6,5,4,3],[2,1,1],[1],[18],[4,3,3,3,3,2,2,2,3],2,7,7,10⟩,
  ⟨[10,8],[7,6,5,4,3],[2,1,1],[1],[10,8],[4,3,3,3,3,2,2,2,3],2,7,7,10⟩⟩

theorem valid47 : table47.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=10) (y:=8) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=10) (b:=1) (by decide) (by decide)).stack (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table48 : Scheme := ⟨38,
  ⟨[11,9],[7,5,4,3,3],[2,2,1,1],[2,1],[20],[7,3,2,2,2,6],2,7,8,11⟩,
  ⟨[11,9],[7,5,4,3,3],[2,2,1,1],[2,1],[11,9],[7,3,2,2,2,6],2,7,8,11⟩⟩

theorem valid48 : table48.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=11) (y:=9) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=7) (b:=1) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=11) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((rectangle (h:=7) (b:=1) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table49 : Scheme := ⟨39,
  ⟨[11,8],[7,6,5,4,3],[2,1,1,1],[1,1],[19],[4,3,3,3,3,2,2,2,3],2,7,7,11⟩,
  ⟨[11,8],[7,6,5,4,3],[2,1,1,1],[1,1],[11,8],[4,3,3,3,3,2,2,2,3],2,7,7,11⟩⟩

theorem valid49 : table49.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=11) (y:=8) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=11) (b:=1) (by decide) (by decide)).stack (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table50 : Scheme := ⟨40,
  ⟨[11,9],[7,6,4,4,3],[2,2,1,1],[2,1],[20],[4,3,3,3,8,3],2,7,8,11⟩,
  ⟨[11,9],[7,6,4,4,3],[2,2,1,1],[2,1],[11,9],[4,3,3,3,8,3],2,7,8,11⟩⟩

theorem valid50 : table50.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=11) (y:=9) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=11) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table51 : Scheme := ⟨41,
  ⟨[11,9],[7,6,5,4,3],[2,2,1,1],[2,1],[20],[4,3,3,3,3,2,2,2,3],2,7,8,11⟩,
  ⟨[11,9],[7,6,5,4,3],[2,2,1,1],[2,1],[11,9],[4,3,3,3,3,2,2,2,3],2,7,8,11⟩⟩

theorem valid51 : table51.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=11) (y:=9) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=11) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

#print axioms valid51
end
end KiwiLean.S0047.FiniteCore.Twist
