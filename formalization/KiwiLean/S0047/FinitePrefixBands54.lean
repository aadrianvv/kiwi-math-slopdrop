import KiwiLean.S0047.FinitePrefixBottom
import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefixBandRank

/-! Four upper columns and a lower staircase at degree 54. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.FiftyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [12,5,4,4,4,6]

def frame : Frame :=
  ⟨[12,9,8,6],[],[4,4,3,3,2,1,1,1],[],
    [12,5,4,4,4,6],[],4,4,5,12⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 19)
    (pos : 6 < a) (low : LowerAt 4 [4,4,3,3,2,1,1,1] (a::l)) :
    Prefix.Band 4 44 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact (((rectangle (h:=12) (b:=1) (by decide) (by decide)).stack
        (adjacent (h:=8) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide))
  exact empty_packet 4

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 19) (pos : 6 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10)
    (extra : LowerAt 4 [4,3,1,1] b) : Plan :=
  .rule ⟨44,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (by decide) target left extra))⟩

def reserve0 := test 10 [3,2,2,2] [10] [3,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve1 := test 10 [2,2,2,2,1] [10] [2,2,2,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve2 := test 10 [3,2,2,1,1] [10] [3,2,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve3 := test 10 [2,2,2,1,1,1] [10] [2,2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve4 := test 10 [3,2,1,1,1,1] [10] [3,2,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve5 := test 10 [2,2,1,1,1,1,1] [10] [2,2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve6 := test 10 [3,1,1,1,1,1,1] [10] [3,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve7 := test 10 [2,1,1,1,1,1,1,1] [10] [2,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve8 := test 10 [1,1,1,1,1,1,1,1,1] [10] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve9 := test 9 [3,2,2,2,1] [9,1] [3,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve10 := test 9 [2,2,2,2,1,1] [9,1] [2,2,2,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve11 := test 9 [3,2,2,1,1,1] [9,1] [3,2,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve12 := test 9 [2,2,2,1,1,1,1] [9,1] [2,2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve13 := test 9 [3,2,1,1,1,1,1] [9,1] [3,2,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve14 := test 9 [2,2,1,1,1,1,1,1] [9,1] [2,2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve15 := test 9 [3,1,1,1,1,1,1,1] [9,1] [3,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve16 := test 9 [2,1,1,1,1,1,1,1,1] [9,1] [2,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve17 := test 9 [1,1,1,1,1,1,1,1,1,1] [9,1] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve18 := test 8 [3,2,2,2,2] [8,2] [3,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve19 := test 8 [2,2,2,2,2,1] [8,2] [2,2,2,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve20 := test 8 [3,2,2,2,1,1] [8,2] [3,2,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve21 := test 8 [2,2,2,2,1,1,1] [8,2] [2,2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve22 := test 8 [3,2,2,1,1,1,1] [8,2] [3,2,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve23 := test 8 [2,2,2,1,1,1,1,1] [8,2] [2,2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve24 := test 8 [3,2,1,1,1,1,1,1] [8,2] [3,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve25 := test 8 [2,2,1,1,1,1,1,1,1] [8,2] [2,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve26 := test 8 [3,1,1,1,1,1,1,1,1] [8,1,1] [3,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve27 := test 8 [2,1,1,1,1,1,1,1,1,1] [8,2] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve28 := test 8 [1,1,1,1,1,1,1,1,1,1,1] [8,1,1] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve29 := test 7 [3,3,2,2,2] [7,3] [3,2,2,2]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve30 := test 7 [3,2,2,2,2,1] [7,3] [2,2,2,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve31 := test 7 [3,3,2,2,1,1] [7,3] [3,2,2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve32 := test 7 [2,2,2,2,2,1,1] [7,2,1] [2,2,2,2,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve33 := test 7 [3,2,2,2,1,1,1] [7,3] [2,2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve34 := test 7 [3,3,2,1,1,1,1] [7,3] [3,2,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve35 := test 7 [2,2,2,2,1,1,1,1] [7,2,1] [2,2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve36 := test 7 [3,2,2,1,1,1,1,1] [7,3] [2,2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve37 := test 7 [3,3,1,1,1,1,1,1] [7,3] [3,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve38 := test 7 [2,2,2,1,1,1,1,1,1] [7,2,1] [2,2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve39 := test 7 [3,2,1,1,1,1,1,1,1] [7,3] [2,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve40 := test 7 [2,2,1,1,1,1,1,1,1,1] [7,2,1] [2,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve41 := test 7 [3,1,1,1,1,1,1,1,1,1] [7,3] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve42 := test 7 [2,1,1,1,1,1,1,1,1,1,1] [7,2,1] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

def reserve43 := test 7 [1,1,1,1,1,1,1,1,1,1,1,1] [7,1,1,1] [1,1,1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (short_nine (by decide) (by decide) (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide))

#print axioms reserve43
end
end KiwiLean.S0047.FiniteCore.Prefix.FiftyFour

/-! Four upper columns and a lower staircase at degree 56. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.FiftySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [12,10,8,6]

def frame : Frame :=
  ⟨[12,10,8,6],[],[4,4,3,3,2,2,1,1],[],
    [12,10,8,6],[],4,4,5,12⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 20)
    (pos : 4 < a) (low : LowerAt 4 [4,4,3,3,2,2,1,1] (a::l)) :
    Prefix.Band 4 46 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact ((((rectangle (h:=12) (b:=1) (by decide) (by decide)).stack
        (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide))
  exact empty_packet 4

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 20) (pos : 4 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10)
    (extra : LowerAt 4 [4,3,2,1] b) : Plan :=
  .rule ⟨46,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (by decide) target left extra))⟩

def reserve0 := test 10 [10] [10] [10]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve1 := test 10 [5,5] [10] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve2 := test 10 [6,4] [10] [6,4]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve3 := test 10 [7,3] [10] [7,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve4 := test 10 [8,2] [10] [8,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve5 := test 10 [9,1] [10] [9,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve6 := test 9 [5,5,1] [9,1] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve7 := test 9 [6,4,1] [9,1] [6,4]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve8 := test 9 [7,3,1] [9,1] [7,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve9 := test 9 [8,2,1] [9,1] [8,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve10 := test 9 [9,1,1] [9,1] [9,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve11 := test 8 [5,5,2] [8,2] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve12 := test 8 [6,4,2] [8,2] [6,4]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve13 := test 8 [7,3,2] [8,2] [7,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve14 := test 8 [8,2,2] [8,2] [8,2]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve15 := test 7 [5,5,3] [7,3] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve16 := test 7 [6,4,3] [7,3] [6,4]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve17 := test 7 [7,3,3] [7,3] [7,3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve18 := test 6 [5,5,4] [6,4] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve19 := test 6 [6,4,4] [6,4] [6,4]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

def reserve20 := test 5 [5,5,5] [5,5] [5,5]
  (by decide) (by decide) (by decide) (by decide)
  (stair_four (by decide))

#print axioms reserve20
end
end KiwiLean.S0047.FiniteCore.Prefix.FiftySix

/-! Four upper columns and a lower staircase at degree 58. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.FiftyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [13,10,8,6]

def frame : Frame :=
  ⟨[13,10,8,6],[],[4,4,3,3,2,2,1,1,1],[],
    [13,10,8,6],[],4,4,5,13⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 21)
    (pos : 4 < a) (low : LowerAt 4 [4,4,3,3,2,2,1,1,1] (a::l)) :
    Prefix.Band 4 48 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact ((((rectangle (h:=13) (b:=1) (by decide) (by decide)).stack
        (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (rectangle (h:=8) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (rectangle (h:=6) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide))
  exact empty_packet 4

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 21) (pos : 4 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10)
    (extra : LowerAt 4 [4,3,2,1,1] b) : Plan :=
  .rule ⟨48,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (by decide) target left extra))⟩

def reserve0 := test 10 [10,1] [10] [10,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[10]) (by decide)).join stair_one)

def reserve1 := test 10 [5,5,1] [10] [5,5,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[5,5]) (by decide)).join stair_one)

def reserve2 := test 10 [6,4,1] [10] [6,4,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[6,4]) (by decide)).join stair_one)

def reserve3 := test 10 [7,3,1] [10] [7,3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[7,3]) (by decide)).join stair_one)

def reserve4 := test 10 [8,2,1] [10] [8,2,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[8,2]) (by decide)).join stair_one)

def reserve5 := test 10 [9,1,1] [10] [9,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[9,1]) (by decide)).join stair_one)

def reserve6 := test 9 [5,5,1,1] [9,1] [5,5,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[5,5]) (by decide)).join stair_one)

def reserve7 := test 9 [6,4,1,1] [9,1] [6,4,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[6,4]) (by decide)).join stair_one)

def reserve8 := test 9 [7,3,1,1] [9,1] [7,3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[7,3]) (by decide)).join stair_one)

def reserve9 := test 9 [8,2,1,1] [9,1] [8,2,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[8,2]) (by decide)).join stair_one)

def reserve10 := test 9 [9,1,1,1] [9,1] [9,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[9,1]) (by decide)).join stair_one)

def reserve11 := test 8 [5,5,2,1] [8,2] [5,5,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[5,5]) (by decide)).join stair_one)

def reserve12 := test 8 [6,4,2,1] [8,2] [6,4,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[6,4]) (by decide)).join stair_one)

def reserve13 := test 8 [7,3,2,1] [8,2] [7,3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[7,3]) (by decide)).join stair_one)

def reserve14 := test 8 [8,2,2,1] [8,2] [8,2,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[8,2]) (by decide)).join stair_one)

def reserve15 := test 7 [5,5,3,1] [7,3] [5,5,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[5,5]) (by decide)).join stair_one)

def reserve16 := test 7 [6,4,3,1] [7,3] [6,4,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[6,4]) (by decide)).join stair_one)

def reserve17 := test 7 [7,3,3,1] [7,3] [7,3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[7,3]) (by decide)).join stair_one)

def reserve18 := test 6 [5,5,4,1] [6,4] [5,5,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[5,5]) (by decide)).join stair_one)

def reserve19 := test 6 [6,4,4,1] [6,4] [6,4,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[6,4]) (by decide)).join stair_one)

def reserve20 := test 5 [5,5,5,1] [5,5] [5,5,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_four (v:=[5,5]) (by decide)).join stair_one)

#print axioms reserve20
end
end KiwiLean.S0047.FiniteCore.Prefix.FiftyEight

/-! Four upper columns and a lower staircase at degree 60. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.Sixty
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [12,9,4,4,4,3,12]

def frame : Frame :=
  ⟨[12,9,8,7],[6,6],[4,3,2,1,1,1],[],
    [12,9,4,4,4,3],[12],5,6,6,12⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 12)
    (pos : 6 < a) (low : LowerAt 4 [4,3,2,1,1,1] (a::l)) :
    Prefix.Band 4 50 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact (((rectangle (h:=12) (b:=1) (by decide) (by decide)).stack
        (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (adjacent (h:=7) (by decide) (by decide)) (by decide) (by decide) (by decide))
  exact (rectangle (h:=6) (b:=2) (by decide) (by decide))

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 12) (pos : 6 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10)
    (extra : LowerAt 4 [1,1] b) : Plan :=
  .rule ⟨50,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (by decide) target left extra))⟩

def reserve0 := test 10 [1,1] [10] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

def reserve1 := test 9 [1,1,1] [9,1] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

def reserve2 := test 8 [2,1,1] [8,2] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

def reserve3 := test 8 [1,1,1,1] [8,1,1] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

def reserve4 := test 7 [3,1,1] [7,3] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

def reserve5 := test 7 [2,1,1,1] [7,2,1] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

def reserve6 := test 7 [1,1,1,1,1] [7,1,1,1] [1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_one.join stair_one)

#print axioms reserve6
end
end KiwiLean.S0047.FiniteCore.Prefix.Sixty

/-! Four upper columns and a lower staircase at degree 62. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.SixtyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [12,10,4,4,4,3,12]

def frame : Frame :=
  ⟨[12,10,8,7],[6,6],[4,3,2,2,1,1],[],
    [12,10,4,4,4,3],[12],5,6,6,12⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 13)
    (pos : 6 < a) (low : LowerAt 4 [4,3,2,2,1,1] (a::l)) :
    Prefix.Band 4 52 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact (((rectangle (h:=12) (b:=1) (by decide) (by decide)).stack
        (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (adjacent (h:=7) (by decide) (by decide)) (by decide) (by decide) (by decide))
  exact (rectangle (h:=6) (b:=2) (by decide) (by decide))

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 13) (pos : 6 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10)
    (extra : LowerAt 4 [2,1] b) : Plan :=
  .rule ⟨52,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (by decide) target left extra))⟩

def reserve0 := test 10 [3] [10] [3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve1 := test 10 [2,1] [10] [2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve2 := test 10 [1,1,1] [10] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve3 := test 9 [3,1] [9,1] [3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve4 := test 9 [2,1,1] [9,1] [2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve5 := test 9 [1,1,1,1] [9,1] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve6 := test 8 [3,2] [8,2] [3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve7 := test 8 [2,2,1] [8,2] [2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve8 := test 8 [3,1,1] [8,1,1] [3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve9 := test 8 [2,1,1,1] [8,2] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve10 := test 8 [1,1,1,1,1] [8,1,1] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve11 := test 7 [3,3] [7,3] [3]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve12 := test 7 [3,2,1] [7,3] [2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve13 := test 7 [2,2,1,1] [7,2,1] [2,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve14 := test 7 [3,1,1,1] [7,3] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve15 := test 7 [2,1,1,1,1] [7,2,1] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

def reserve16 := test 7 [1,1,1,1,1,1] [7,1,1,1] [1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  (stair_two (by decide))

#print axioms reserve16
end
end KiwiLean.S0047.FiniteCore.Prefix.SixtyTwo

/-! Four upper columns and a lower staircase at degree 64. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.SixtyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [13,10,4,4,4,3,12]

def frame : Frame :=
  ⟨[13,10,8,7],[6,6],[4,3,2,2,1,1,1],[],
    [13,10,4,4,4,3],[12],5,6,6,13⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 14)
    (pos : 6 < a) (low : LowerAt 4 [4,3,2,2,1,1,1] (a::l)) :
    Prefix.Band 4 54 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact (((rectangle (h:=13) (b:=1) (by decide) (by decide)).stack
        (rectangle (h:=10) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
        (adjacent (h:=7) (by decide) (by decide)) (by decide) (by decide) (by decide))
  exact (rectangle (h:=6) (b:=2) (by decide) (by decide))

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 14) (pos : 6 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10)
    (extra : LowerAt 4 [2,1,1] b) : Plan :=
  .rule ⟨54,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (by decide) target left extra))⟩

def reserve0 := test 10 [3,1] [10] [3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[3]) (by decide)).join stair_one)

def reserve1 := test 10 [2,1,1] [10] [2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[2,1]) (by decide)).join stair_one)

def reserve2 := test 10 [1,1,1,1] [10] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

def reserve3 := test 9 [3,1,1] [9,1] [3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[3]) (by decide)).join stair_one)

def reserve4 := test 9 [2,1,1,1] [9,1] [2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[2,1]) (by decide)).join stair_one)

def reserve5 := test 9 [1,1,1,1,1] [9,1] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

def reserve6 := test 8 [3,2,1] [8,2] [3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[3]) (by decide)).join stair_one)

def reserve7 := test 8 [2,2,1,1] [8,2] [2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[2,1]) (by decide)).join stair_one)

def reserve8 := test 8 [3,1,1,1] [8,1,1] [3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[3]) (by decide)).join stair_one)

def reserve9 := test 8 [2,1,1,1,1] [8,2] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

def reserve10 := test 8 [1,1,1,1,1,1] [8,1,1] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

def reserve11 := test 7 [3,3,1] [7,3] [3,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[3]) (by decide)).join stair_one)

def reserve12 := test 7 [3,2,1,1] [7,3] [2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[2,1]) (by decide)).join stair_one)

def reserve13 := test 7 [2,2,1,1,1] [7,2,1] [2,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[2,1]) (by decide)).join stair_one)

def reserve14 := test 7 [3,1,1,1,1] [7,3] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

def reserve15 := test 7 [2,1,1,1,1,1] [7,2,1] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

def reserve16 := test 7 [1,1,1,1,1,1,1] [7,1,1,1] [1,1,1,1]
  (by decide) (by decide) (by decide) (by decide)
  ((stair_two (v:=[1,1,1]) (by decide)).join stair_one)

#print axioms reserve16
end
end KiwiLean.S0047.FiniteCore.Prefix.SixtyFour
