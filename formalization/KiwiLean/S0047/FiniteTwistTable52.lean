import KiwiLean.S0047.FiniteTwistScheme

namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def table52 : Scheme := ⟨42,
  ⟨[12,9],[7,6,4,4,3],[2,2,1,1,1],[2,1,1],[21],[4,3,3,3,8,3],2,7,8,12⟩,
  ⟨[12,9],[7,6,4,4,3],[2,2,1,1,1],[2,1,1],[12,9],[4,3,3,3,8,3],2,7,8,12⟩⟩

theorem valid52 : table52.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=12) (y:=9) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=12) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table53 : Scheme := ⟨43,
  ⟨[12,9],[7,6,5,4,3],[2,2,1,1,1],[2,1,1],[21],[4,3,3,3,3,2,2,2,3],2,7,8,12⟩,
  ⟨[12,9],[7,6,5,4,3],[2,2,1,1,1],[2,1,1],[12,9],[4,3,3,3,3,2,2,2,3],2,7,8,12⟩⟩

theorem valid53 : table53.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=12) (y:=9) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=12) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=6) (by decide) (by decide)).stack (adjacent (h:=4) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table54 : Scheme := ⟨44,
  ⟨[12,9],[8,6,4,4,3,3],[2,1,1,1],[1,1],[21],[8,6,8,6],2,8,8,12⟩,
  ⟨[12,9],[8,6,4,4,3,3],[2,1,1,1],[1,1],[12,9],[8,6,8,6],2,8,8,12⟩⟩

theorem valid54 : table54.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=12) (y:=9) (by decide) (by decide) (by decide)
  · exact (((rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=12) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (((rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table56 : Scheme := ⟨46,
  ⟨[12,10],[8,6,4,4,3,3],[2,2,1,1],[2,1],[22],[8,6,8,6],2,8,9,12⟩,
  ⟨[12,10],[8,6,4,4,3,3],[2,2,1,1],[2,1],[12,10],[8,6,8,6],2,8,9,12⟩⟩

theorem valid56 : table56.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=12) (y:=10) (by decide) (by decide) (by decide)
  · exact (((rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=12) (b:=1) (by decide) (by decide)).stack (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (((rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table58 : Scheme := ⟨48,
  ⟨[13,10],[8,6,4,4,3,3],[2,2,1,1,1],[2,1,1],[23],[8,6,8,6],2,8,9,13⟩,
  ⟨[13,10],[8,6,4,4,3,3],[2,2,1,1,1],[2,1,1],[13,10],[8,6,8,6],2,8,9,13⟩⟩

theorem valid58 : table58.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=13) (y:=10) (by decide) (by decide) (by decide)
  · exact (((rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=13) (b:=1) (by decide) (by decide)).stack (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (((rectangle (h:=8) (b:=1) (by decide) (by decide)).stack (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=4) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (rectangle (h:=3) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table60 : Scheme := ⟨50,
  ⟨[12,9],[8,7,6,6,4,3],[2,1,1,1],[1,1],[21],[4,4,4,3,12,2,2,2,1],2,8,8,12⟩,
  ⟨[12,9],[8,7,6,6,4,3],[2,1,1,1],[1,1],[12,9],[4,4,4,3,12,2,2,2,1],2,8,8,12⟩⟩

theorem valid60 : table60.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=12) (y:=9) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=7) (by decide) (by decide)).stack (rectangle (h:=6) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=12) (b:=1) (by decide) (by decide)).stack (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=7) (by decide) (by decide)).stack (rectangle (h:=6) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table62 : Scheme := ⟨52,
  ⟨[12,10],[8,7,6,6,4,3],[2,2,1,1],[2,1],[22],[4,4,4,3,12,2,2,2,1],2,8,9,12⟩,
  ⟨[12,10],[8,7,6,6,4,3],[2,2,1,1],[2,1],[12,10],[4,4,4,3,12,2,2,2,1],2,8,9,12⟩⟩

theorem valid62 : table62.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=12) (y:=10) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=7) (by decide) (by decide)).stack (rectangle (h:=6) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=12) (b:=1) (by decide) (by decide)).stack (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=7) (by decide) (by decide)).stack (rectangle (h:=6) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

def table64 : Scheme := ⟨54,
  ⟨[13,10],[8,7,6,6,4,3],[2,2,1,1,1],[2,1,1],[23],[4,4,4,3,12,2,2,2,1],2,8,9,13⟩,
  ⟨[13,10],[8,7,6,6,4,3],[2,2,1,1,1],[2,1,1],[13,10],[4,4,4,3,12,2,2,2,1],2,8,9,13⟩⟩

theorem valid64 : table64.Valid := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,⟨by decide +kernel,?_,?_⟩,by decide +kernel⟩
  · exact merged (x:=13) (y:=10) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=7) (by decide) (by decide)).stack (rectangle (h:=6) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact (rectangle (h:=13) (b:=1) (by decide) (by decide)).stack (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact ((adjacent (h:=7) (by decide) (by decide)).stack (rectangle (h:=6) (b:=2) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack (adjacent (h:=3) (by decide) (by decide)) (by decide) (by decide) (by decide)

#print axioms valid64
end
end KiwiLean.S0047.FiniteCore.Twist
