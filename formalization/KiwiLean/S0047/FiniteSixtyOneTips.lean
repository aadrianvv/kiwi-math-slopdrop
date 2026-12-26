import KiwiLean.S0047.FiniteDonorReach
import KiwiLean.S0047.FiniteSixtyOneSource

/-! When only one column reaches the third row, a pair of columns
of heights h and 2 can be paid for by a signed packet of size h+2.
All the unpaid cells are in the first two rows. -/
namespace KiwiLean.S0047.FiniteCore.SixtyOne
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

theorem two_rows {μ : YoungDiagram} (t : Tableau 61 μ) (second : μ.colLen 1 = 2) :
    μ.colLen 0 + (μ.rowLen 0 + μ.rowLen 1) = 63 := by
  have size : μ.card = 61 := by simpa using (Fintype.card_congr t).symm
  have H := corner_equality μ 1
  rw [second,size] at H
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at H
  omega

private theorem tip_packet {μ : YoungDiagram} {s w : List ℕ} {h : ℕ}
    (t : Tableau 61 μ) (second : μ.colLen 1 = 2) (height : μ.colLen 0 = h)
    (lo : 7 ≤ h) (hi : h ≤ 9)
    (S : Both (rowsShape s) (columnShape [h,2]))
    (D : PacketData 51 s w)
    (W : packetBound w 1 12 ≤ 12) (M : packetBound w 0 0 = 59-h) :
    Both (finiteSource 51) μ := by
  have A := two_rows t second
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
  apply packet_transfer S D t
  · intro j _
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
  intro k hk _
  by_cases first : k = 1
  · subst k
    refine ⟨12,?_⟩
    simp only [rowPrefix,Finset.sum_range_one,top]
    omega
  refine ⟨0,?_⟩
  have X : packetBound w k 0 = 59-h := by simpa [packetBound] using M
  rw [X]
  have G (j : ℕ) (hj : 2 ≤ j) :
      59-h + rowPrefix (columnShape [h,2]) j ≤ rowPrefix μ j := by
    induction j,hj using Nat.le_induction with
    | base =>
      simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,top,next]
      omega
    | succ i ge ih =>
      rw [rowPrefix_succ,rowPrefix_succ,same i ge]
      omega
  exact G k (by omega)

theorem tip {μ : YoungDiagram} (t : Tableau 61 μ) (second : μ.colLen 1 = 2)
    (lo : 7 ≤ μ.colLen 0) (hi : μ.colLen 0 ≤ 9) : Both (finiteSource 51) μ := by
  rcases (by omega : μ.colLen 0 = 7 ∨ μ.colLen 0 = 8 ∨ μ.colLen 0 = 9) with E|E|E
  · have S := seed (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact tip_packet (w:=[12,10,8,7,6,5,2,2]) t second E (by decide) (by decide)
      S (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have S := seed (n:=10) [4,3,2,1] [8,2] [2,2,1,1,1,1,1,1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact tip_packet (w:=[12,10,8,7,6,5,2,1]) t second E (by decide) (by decide)
      S (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have S := seed (n:=11) [5,3,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact tip_packet (w:=[12,10,8,7,6,4,2,1]) t second E (by decide) (by decide)
      S (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms tip
end
end KiwiLean.S0047.FiniteCore.SixtyOne
