import KiwiLean.S0047.FiniteTwistScheme

namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def table26 : Scheme := ⟨16,
  ⟨[7,6],[4,4],[2,2,1],[2],[13],[8],3,4,5,7⟩,
  ⟨[7,6],[4,4],[2,2,1],[2],[7,6],[8],3,4,5,7⟩⟩

theorem valid26 : table26.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=7) (y:=6) (by decide) (by decide) (by decide)
  · exact rectangle (h:=4) (b:=2) (by decide) (by decide)
  · exact (rectangle (h:=7) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact rectangle (h:=4) (b:=2) (by decide) (by decide)

def table27 : Scheme := ⟨17,
  ⟨[8,6],[4,3],[2,2,1,1],[2,1],[14],[2,2,2,1],2,4,5,8⟩,
  ⟨[8,6],[4,3],[2,2,1,1],[2,1],[8,6],[2,2,2,1],2,4,5,8⟩⟩

theorem valid27 : table27.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=8) (y:=6) (by decide) (by decide) (by decide)
  · exact adjacent (h:=3) (by decide) (by decide)
  · exact (rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact adjacent (h:=3) (by decide) (by decide)

def table28 : Scheme := ⟨18,
  ⟨[7,6],[5,4,3],[2,1],[],[13],[3,2,2,2,3],2,5,5,7⟩,
  ⟨[7,6],[5,4,3],[2,1],[],[7,6],[3,2,2,2,3],2,5,5,7⟩⟩

theorem valid28 : table28.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=7) (y:=6) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=7) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table29 : Scheme := ⟨19,
  ⟨[8,6],[5,3,3],[2,1,1],[1],[14],[5,6],2,5,5,8⟩,
  ⟨[8,6],[5,3,3],[2,1,1],[1],[8,6],[5,6],2,5,5,8⟩⟩

theorem valid29 : table29.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=8) (y:=6) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table30 : Scheme := ⟨20,
  ⟨[8,6],[5,4,3],[2,1,1],[1],[14],[3,2,2,2,3],2,5,5,8⟩,
  ⟨[8,6],[5,4,3],[2,1,1],[1],[8,6],[3,2,2,2,3],2,5,5,8⟩⟩

theorem valid30 : table30.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=8) (y:=6) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table31 : Scheme := ⟨21,
  ⟨[9,6],[5,3,3],[2,1,1,1],[1,1],[15],[5,6],2,5,5,9⟩,
  ⟨[9,6],[5,3,3],[2,1,1,1],[1,1],[9,6],[5,6],2,5,5,9⟩⟩

theorem valid31 : table31.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=9) (y:=6) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=9) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table32 : Scheme := ⟨22,
  ⟨[9,6],[5,4,3],[2,1,1,1],[1,1],[15],[3,2,2,2,3],2,5,5,9⟩,
  ⟨[9,6],[5,4,3],[2,1,1,1],[1,1],[9,6],[3,2,2,2,3],2,5,5,9⟩⟩

theorem valid32 : table32.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=9) (y:=6) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=9) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (adjacent (h:=4) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table33 : Scheme := ⟨23,
  ⟨[9,7],[5,3,3],[2,2,1,1],[2,1],[16],[5,6],2,5,6,9⟩,
  ⟨[9,7],[5,3,3],[2,2,1,1],[2,1],[9,7],[5,6],2,5,6,9⟩⟩

theorem valid33 : table33.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=9) (y:=7) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=9) (b:=1) (by decide) (by decide)).stack (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=5) (b:=1) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

#print axioms valid33
end
end KiwiLean.S0047.FiniteCore.Twist
