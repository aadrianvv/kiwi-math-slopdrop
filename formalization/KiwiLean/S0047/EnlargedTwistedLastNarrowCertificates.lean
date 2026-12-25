import KiwiLean.S0047.EnlargedTwistedLastNarrowWitness
namespace KiwiLean.S0047.ColumnLR
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def bitsOfIndices {w:ℕ}(colors:List (List ℕ))(c:ℕ)(j:Fin w):ℕ:=
  if j.val∈colors.getD c [] then 1 else 0
lemma bits_indices_bound {w:ℕ}(colors:List (List ℕ)):∀ c (j:Fin w),bitsOfIndices colors c j≤1:=by
  intro c j;unfold bitsOfIndices;split_ifs <;>omega

def lastRows0:List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
def lastShort0:List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def lastColors0:List (List ℕ) := [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [2, 3, 4, 5, 6, 7, 8, 16], [9, 10, 11, 16], [1, 12, 13], [13, 14, 15], [13, 14, 15], [13, 14, 15], [14, 15], [1, 16], [1, 16]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem last_width_case0 (μ:YoungDiagram)(rowsEq:μ.rowLens=lastRows0):
    Both (enlarged 10 (15/2) (1+15%2) (by decide) (by decide)) μ:=by
  apply both_of_last_width_witness (r:=15) (by decide) μ lastRows0 lastShort0 rowsEq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [lastShort0]) (bitsOfIndices lastColors0) (bits_indices_bound lastColors0)
  · decide +kernel
  · intro j hj;interval_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · apply finite_col_counts;decide +kernel
  · decide +kernel

def lastRows1:List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 1]
def lastShort1:List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def lastColors1:List (List ℕ) := [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [2, 3, 4, 5, 6, 7, 8, 17], [1, 9, 10, 11], [1, 12, 13], [13, 14, 15], [14, 15, 16], [14, 15, 16], [14, 15], [16, 17], [1, 17]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem last_width_case1 (μ:YoungDiagram)(rowsEq:μ.rowLens=lastRows1):
    Both (enlarged 10 (17/2) (1+17%2) (by decide) (by decide)) μ:=by
  apply both_of_last_width_witness (r:=17) (by decide) μ lastRows1 lastShort1 rowsEq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [lastShort1]) (bitsOfIndices lastColors1) (bits_indices_bound lastColors1)
  · decide +kernel
  · intro j hj;interval_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · apply finite_col_counts;decide +kernel
  · decide +kernel

def lastRows2:List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 1]
def lastShort2:List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def lastColors2:List (List ℕ) := [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [1, 2, 3, 4, 5, 6, 7, 8], [1, 9, 10, 11], [1, 12, 13], [13, 14, 15], [14, 15, 16], [14, 15, 16], [14, 15], [16, 17], [16, 17]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem last_width_case2 (μ:YoungDiagram)(rowsEq:μ.rowLens=lastRows2):
    Both (enlarged 10 (17/2) (1+17%2) (by decide) (by decide)) μ:=by
  apply both_of_last_width_witness (r:=17) (by decide) μ lastRows2 lastShort2 rowsEq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [lastShort2]) (bitsOfIndices lastColors2) (bits_indices_bound lastColors2)
  · decide +kernel
  · intro j hj;interval_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · apply finite_col_counts;decide +kernel
  · decide +kernel

def lastRows3:List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4]
def lastShort3:List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def lastColors3:List (List ℕ) := [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [3, 4, 5, 6, 7, 8, 9, 17], [1, 10, 11, 12], [1, 13, 14], [13, 14, 15], [14, 15, 16], [14, 15, 16], [15, 16], [16, 17], [1, 17]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem last_width_case3 (μ:YoungDiagram)(rowsEq:μ.rowLens=lastRows3):
    Both (enlarged 10 (17/2) (1+17%2) (by decide) (by decide)) μ:=by
  apply both_of_last_width_witness (r:=17) (by decide) μ lastRows3 lastShort3 rowsEq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [lastShort3]) (bitsOfIndices lastColors3) (bits_indices_bound lastColors3)
  · decide +kernel
  · intro j hj;interval_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · apply finite_col_counts;decide +kernel
  · decide +kernel


#print axioms last_width_case0
#print axioms last_width_case1
#print axioms last_width_case2
#print axioms last_width_case3
end KiwiLean.S0047.ColumnLR
