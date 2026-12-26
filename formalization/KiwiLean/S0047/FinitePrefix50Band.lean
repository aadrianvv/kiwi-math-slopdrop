import KiwiLean.S0047.FinitePrefixFour
import KiwiLean.S0047.FinitePrefixTree
import KiwiLean.S0047.FinitePrefixBandRank

/-! A four-column upper band at degree 50 with no intervening packet. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.Fifty
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [11,9,4,3,3,3]

def frame : Frame := ⟨[11,9,7,6],[],[4,4,3,2,2,1,1],[],loads,[],4,4,5,11⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 17)
    (pos : 6 < a) (low : LowerAt 4 [4,4,3,2,2,1,1] (a::l)) :
    Prefix.Band 4 40 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact ((rectangle (h:=11) (b:=1) (by decide) (by decide)).stack
      (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
      (adjacent (h:=6) (by decide) (by decide)) (by decide) (by decide) (by decide)
  exact empty_packet 4

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 17) (pos : 6 < a)
    (target : (a::l).Perm (b++v)) (left : v.sum = 10) (right : b.sum = 7)
    (low : ∀ i ∈ b, i ≤ 3) (wide : 4 ≤ (columnShape b).rowLen 0)
    (two : 6 ≤ (columnShape b).rowLen 0 + (columnShape b).rowLen 1) : Plan :=
  .rule ⟨40,bandCheck loads (a::l),band_sound (reserve size pos
    (lower_four (s:=[4,2,1]) (by decide) target left ⟨true,short_four right low wide two⟩))⟩

def reserve0 := test 10 [2,2,2,1] [10] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve1 := test 10 [3,2,1,1] [10] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve2 := test 10 [2,2,1,1,1] [10] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve3 := test 10 [3,1,1,1,1] [10] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve4 := test 10 [2,1,1,1,1,1] [10] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve5 := test 10 [1,1,1,1,1,1,1] [10] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve6 := test 9 [2,2,2,1,1] [9,1] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve7 := test 9 [3,2,1,1,1] [9,1] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve8 := test 9 [2,2,1,1,1,1] [9,1] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve9 := test 9 [3,1,1,1,1,1] [9,1] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve10 := test 9 [2,1,1,1,1,1,1] [9,1] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve11 := test 9 [1,1,1,1,1,1,1,1] [9,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve12 := test 8 [2,2,2,2,1] [8,2] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve13 := test 8 [3,2,2,1,1] [8,2] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve14 := test 8 [2,2,2,1,1,1] [8,2] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve15 := test 8 [3,2,1,1,1,1] [8,2] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve16 := test 8 [2,2,1,1,1,1,1] [8,2] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve17 := test 8 [3,1,1,1,1,1,1] [8,1,1] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve18 := test 8 [2,1,1,1,1,1,1,1] [8,2] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve19 := test 8 [1,1,1,1,1,1,1,1,1] [8,1,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve20 := test 7 [3,2,2,2,1] [7,3] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve21 := test 7 [3,3,2,1,1] [7,3] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve22 := test 7 [2,2,2,2,1,1] [7,2,1] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve23 := test 7 [3,2,2,1,1,1] [7,3] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve24 := test 7 [3,3,1,1,1,1] [7,3] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve25 := test 7 [2,2,2,1,1,1,1] [7,2,1] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve26 := test 7 [3,2,1,1,1,1,1] [7,3] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve27 := test 7 [2,2,1,1,1,1,1,1] [7,2,1] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve28 := test 7 [3,1,1,1,1,1,1,1] [7,3] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve29 := test 7 [2,1,1,1,1,1,1,1,1] [7,2,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve30 := test 7 [1,1,1,1,1,1,1,1,1,1] [7,1,1,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

#print axioms reserve30
end
end KiwiLean.S0047.FiniteCore.Prefix.Fifty
