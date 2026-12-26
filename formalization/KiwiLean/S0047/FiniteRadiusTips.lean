import KiwiLean.S0047.FiniteRadiusBoundary
import KiwiLean.S0047.FiniteDonorReach

/-! Three short packets settle all the second-column exceptions
at radii one and two. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0

private theorem seed {n : ℕ} (s a v : List ℕ)
    (sort : s.SortedGE) (pos : ∀ i ∈ s, 0 < i)
    (turn : ShortTurn a v) (size : s.sum = n) (size' : v.sum = n)
    (check : ∀ q : Bool, 0 < shortNumerator n s v q) :
    Both (rowsShape s) (columnShape a) := by
  let A := ofRowLens s sort
  let B := ofRowLens v turn.1
  have E : A.rowLens = s := rowLens_ofRowLens_eq_self pos
  have F : B.rowLens = v := rowLens_ofRowLens_eq_self turn.2.1
  have S : rowsShape s = A := by rw [←E,rowsShape_rowLens]
  have V : columnShape a = B := by
    have H := source_turn (short_turn turn)
    rw [rowsShape,transpose_transpose,←F,rowsShape_rowLens] at H
    exact H
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have D : B.card = n := by rw [←sum_rowLens_eq_card,F,size']
  let r := canonicalTableau A C
  let t := canonicalTableau B D
  rw [S,V]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q shorterEndpoint (shorter_genuine r) (shorter_genuine t)
  rw [E,F,←short_numerator_eq]
  exact check q

private theorem restore {μ : YoungDiagram} {s w : List ℕ} {h r : ℕ}
    (size : μ.card = 55+2*r) (rp : 1 ≤ r)
    (second : μ.colLen 1 = 2) (height : μ.colLen 0 = h)
    (lo : 5 ≤ h) (hi : h ≤ 7)
    (S : Both (rowsShape s) (columnShape [h,2]))
    (D : (s++w).Perm (witness r).rowLens)
    (W : packetBound w 1 11 ≤ 11) (pos : ∀ i ∈ w, 0 < i) (mass : 0 < w.sum) :
    Both (witness r) μ := by
  have A := corner_equality μ 1
  rw [second] at A
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at A
  have B := μ.rowLen_anti 0 1 (by decide)
  have C : 2 ≤ μ.rowLen 1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 1))
  have top : (columnShape [h,2]).rowLen 0 = 2 := by
    simp [columnShape_rowLen,show 0 < h by omega]
  have next : (columnShape [h,2]).rowLen 1 = 2 := by
    simp [columnShape_rowLen,show 1 < h by omega]
  have same (j : ℕ) (hj : 2 ≤ j) : (columnShape [h,2]).rowLen j = μ.rowLen j := by
    have one : μ.rowLen j ≤ 1 := by
      by_contra! L
      have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr L)
      omega
    have pos : 0 < μ.rowLen j ↔ j < h := by rw [←mem_iff_lt_rowLen,mem_iff_lt_colLen,height]
    simp only [columnShape_rowLen,List.countP_cons,List.countP_nil,decide_eq_true_eq]
    split_ifs <;> omega
  have G : GapFits (columnShape [h,2]) μ := by
    intro j _
    by_cases zero : j = 0
    · subst j
      rw [show 0+1 = 1 by decide]
      omega
    by_cases first : j = 1
    · subst j
      have := same 2 le_rfl
      rw [show 1+1 = 2 by decide]
      omega
    rw [same j (by omega),same (j+1) (by omega),Nat.add_comm]
  obtain ⟨ν,E,_⟩ := gap_split G
  have R : vAdd (rowsShape s) (rowsShape w) = witness r := by
    rw [←rowsShape_append,rowsShape_perm D,rowsShape_rowLens]
  have C : ν.card = w.sum := by
    have X := congrArg YoungDiagram.card E
    have Y := congrArg YoungDiagram.card R
    rw [hAdd_card] at X
    rw [vAdd_card,weight,show (rowsShape w).card = w.sum by
      rw [rowsShape,card_transpose,columnShape_card]] at Y
    have := (S true).1
    omega
  have H : ν.colLen 0 ≤ 2 := by
    by_contra! L
    have P := mem_iff_lt_rowLen.mp (show (2,0) ∈ ν from mem_iff_lt_colLen.mpr L)
    have X := same 2 le_rfl
    rw [←E,hAdd_row] at X
    omega
  have Y : SomeSign (rowsShape w) ν := by
    apply ordinary_of_packet_bounds w pos mass C
    intro k hk lim
    have eq : k = 1 := by omega
    subst k
    refine ⟨11,?_⟩
    have X : μ.rowLen 0 = 2 + ν.rowLen 0 := by rw [←E,hAdd_row,top]
    simp only [rowPrefix,Finset.sum_range_one]
    omega
  rw [←R,←E]
  exact S.vertical Y

private theorem rows (r : ℕ) : (witness r).rowLens =
    (List.range (enlargedHeight 10 (r/2) (1+r%2) 0)).map (enlargedHeight 10 (r/2) (1+r%2)) := by
  have col (i : ℕ) : (witness r).colLen i = enlargedHeight 10 (r/2) (1+r%2) i := enlarged_colLen ..
  have self : (witness r).transpose = witness r := enlarged_self_transpose ..
  have first : (witness r).rowLen 0 = enlargedHeight 10 (r/2) (1+r%2) 0 := by
    rw [←self,rowLen_transpose,col]
  rw [←self,←true_columns,first,show (witness r).colLen = _ from funext col]

theorem tip {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r) (rp : 1 ≤ r) (ru : r ≤ 2)
    (second : μ.colLen 1 = 2) (lo : 5 ≤ μ.colLen 0) (hi : μ.colLen 0 ≤ 7) :
    Both (witness r) μ := by
  rcases (by omega : μ.colLen 0 = 5 ∨ μ.colLen 0 = 6 ∨ μ.colLen 0 = 7) with E|E|E
  · have S := seed (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rcases (by omega : r = 1 ∨ r = 2) with rfl|rfl
    · exact restore (w:=[11,9,8,7,6,5,3,1]) size rp second E (by decide) (by decide) S
        (by rw [rows];decide +kernel) (by decide +kernel) (by decide) (by decide)
    · exact restore (w:=[11,10,8,7,6,5,3,2]) size rp second E (by decide) (by decide) S
        (by rw [rows];decide +kernel) (by decide +kernel) (by decide) (by decide)
  · have S := seed (n:=8) [4,3,1] [6,2] [2,2,1,1,1,1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rcases (by omega : r = 1 ∨ r = 2) with rfl|rfl
    · exact restore (w:=[11,9,8,7,6,5,2,1]) size rp second E (by decide) (by decide) S
        (by rw [rows];decide +kernel) (by decide +kernel) (by decide) (by decide)
    · exact restore (w:=[11,10,8,7,6,5,2,2]) size rp second E (by decide) (by decide) S
        (by rw [rows];decide +kernel) (by decide +kernel) (by decide) (by decide)
  · have S := seed (n:=9) [4,3,2] [7,2] [2,2,1,1,1,1,1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rcases (by omega : r = 1 ∨ r = 2) with rfl|rfl
    · exact restore (w:=[11,9,8,7,6,5,1,1]) size rp second E (by decide) (by decide) S
        (by rw [rows];decide +kernel) (by decide +kernel) (by decide) (by decide)
    · exact restore (w:=[11,10,8,7,6,5,2,1]) size rp second E (by decide) (by decide) S
        (by rw [rows];decide +kernel) (by decide +kernel) (by decide) (by decide)

#print axioms tip
end
end KiwiLean.S0047.FiniteCore.Radius
