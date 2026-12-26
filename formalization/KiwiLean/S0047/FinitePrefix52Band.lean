import KiwiLean.S0047.FinitePrefixFour
import KiwiLean.S0047.FinitePrefixTree
import KiwiLean.S0047.FinitePrefixBandRank

/-! A four-column upper band at degree 52 with no intervening packet. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.FiftyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [12,9,4,3,3,3]

def frame : Frame := ⟨[12,9,7,6],[],[4,4,3,2,2,1,1,1],[],loads,[],4,4,5,12⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 18)
    (pos : 6 < a) (low : LowerAt 4 [4,4,3,2,2,1,1,1] (a::l)) :
    Prefix.Band 4 42 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact ((rectangle (h:=12) (b:=1) (by decide) (by decide)).stack
      (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
      (adjacent (h:=6) (by decide) (by decide)) (by decide) (by decide) (by decide)
  exact empty_packet 4

theorem extend {c b v : List ℕ}
    (target : c.Perm ((b++v)++[1])) (left : v.sum = 10)
    (extra : LowerAt 4 [4,2,1] b) : LowerAt 4 [4,4,3,2,2,1,1,1] c := by
  obtain ⟨p,h⟩ := lower_four (u:=[4,4,3,2,2,1,1]) (by decide)
    (List.Perm.refl _) left extra
  have one : LowerAt 4 [1] [1] := by
    have E : columnShape [1] = staircase 1 := by
      apply eq_of_rows
      intro i
      rw [columnShape_rowLen,staircase_rowLen]
      simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
      split_ifs <;>omega
    unfold LowerAt
    rw [E]
    exact bottom_cyclic_some (by decide : 1 ≤ 1) (by decide)
      (by rw [staircase_colLen];decide) (stairTableau 1)
  obtain ⟨q,g⟩ := one
  unfold LowerAt
  change ∃ r, Masked (bottomLetters 4 64) (columnShape ([4,4,3,2,2,1,1]++[1]))
    (columnShape c) r
  rw [Marked.perm_shape target,rev_append,rev_append]
  exact ⟨_,g.horizontal h (hAdd_bounded (bounded (by decide)) (bounded (by decide)))⟩

def test (a : ℕ) (l v b : List ℕ) (size : a+l.sum = 18) (pos : 6 < a)
    (target : (a::l).Perm ((b++v)++[1])) (left : v.sum = 10) (right : b.sum = 7)
    (low : ∀ i ∈ b, i ≤ 3) (wide : 4 ≤ (columnShape b).rowLen 0)
    (two : 6 ≤ (columnShape b).rowLen 0 + (columnShape b).rowLen 1) : Plan :=
  .rule ⟨42,bandCheck loads (a::l),band_sound (reserve size pos
    (extend target left ⟨true,short_four right low wide two⟩))⟩

def reserve0 := test 10 [2,2,2,1,1] [10] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve1 := test 10 [3,2,1,1,1] [10] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve2 := test 10 [2,2,1,1,1,1] [10] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve3 := test 10 [3,1,1,1,1,1] [10] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve4 := test 10 [2,1,1,1,1,1,1] [10] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve5 := test 10 [1,1,1,1,1,1,1,1] [10] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve6 := test 9 [2,2,2,1,1,1] [9,1] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve7 := test 9 [3,2,1,1,1,1] [9,1] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve8 := test 9 [2,2,1,1,1,1,1] [9,1] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve9 := test 9 [3,1,1,1,1,1,1] [9,1] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve10 := test 9 [2,1,1,1,1,1,1,1] [9,1] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve11 := test 9 [1,1,1,1,1,1,1,1,1] [9,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve12 := test 8 [2,2,2,2,1,1] [8,2] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve13 := test 8 [3,2,2,1,1,1] [8,2] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve14 := test 8 [2,2,2,1,1,1,1] [8,2] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve15 := test 8 [3,2,1,1,1,1,1] [8,2] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve16 := test 8 [2,2,1,1,1,1,1,1] [8,2] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve17 := test 8 [3,1,1,1,1,1,1,1] [8,1,1] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve18 := test 8 [2,1,1,1,1,1,1,1,1] [8,2] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve19 := test 8 [1,1,1,1,1,1,1,1,1,1] [8,1,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve20 := test 7 [3,2,2,2,1,1] [7,3] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve21 := test 7 [3,3,2,1,1,1] [7,3] [3,2,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve22 := test 7 [2,2,2,2,1,1,1] [7,2,1] [2,2,2,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve23 := test 7 [3,2,2,1,1,1,1] [7,3] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve24 := test 7 [3,3,1,1,1,1,1] [7,3] [3,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve25 := test 7 [2,2,2,1,1,1,1,1] [7,2,1] [2,2,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve26 := test 7 [3,2,1,1,1,1,1,1] [7,3] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve27 := test 7 [2,2,1,1,1,1,1,1,1] [7,2,1] [2,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve28 := test 7 [3,1,1,1,1,1,1,1,1] [7,3] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve29 := test 7 [2,1,1,1,1,1,1,1,1,1] [7,2,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

def reserve30 := test 7 [1,1,1,1,1,1,1,1,1,1,1] [7,1,1,1] [1,1,1,1,1,1,1]
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by simp only [columnShape_rowLen]; decide) (by simp only [columnShape_rowLen]; decide)

#print axioms reserve30
end
end KiwiLean.S0047.FiniteCore.Prefix.FiftyTwo
