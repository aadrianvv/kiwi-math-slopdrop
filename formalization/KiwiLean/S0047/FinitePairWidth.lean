import KiwiLean.S0047.FinitePairPieri

/-! Any target of width at most two and height exactly two less
than its degree contributes with both exchange signs if the pair
test exceeds the one-box bound. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl OAI.Saxl.Columns Finset YoungDiagram Shape
noncomputable section
open scoped Classical

theorem two_cols {μ : YoungDiagram} (w : μ.rowLen 0 ≤ 2) :
    μ.colLen 0+μ.colLen 1 = μ.card := by
  have E := rowPrefix_eq_card μ.transpose (k:=2) (by rwa [colLen_transpose])
  simpa only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose,card_transpose,
    zero_add] using E

theorem thin_eq {μ ν : YoungDiagram} (w : μ.rowLen 0 ≤ 2) (v : ν.rowLen 0 ≤ 2)
    (same : μ.card = ν.card) (height : μ.colLen 0 = ν.colLen 0) : μ = ν := by
  have E : μ.transpose = ν.transpose := by
    apply eq_of_rows
    intro i
    by_cases h : i < 2
    · rw [rowLen_transpose,rowLen_transpose]
      have := two_cols w
      have := two_cols v
      interval_cases i <;> omega
    rw [rowLen_zero_of_height_le μ.transpose (i:=i) (by rw [colLen_transpose];omega),
      rowLen_zero_of_height_le ν.transpose (i:=i) (by rw [colLen_transpose];omega)]
  simpa only [transpose_transpose] using congrArg YoungDiagram.transpose E

lemma two_col_cases {n : ℕ} (hn : 0 < n) (q : Nat.Partition (n+2))
    (pieri : (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition hn)))
    {μ : YoungDiagram} (sz : μ.card = n+2) (w : μ.rowLen 0 ≤ 2) (h : μ.colLen 0 = n) :
    q = conjugateHook (n+2) 1 (by omega) ∨ q = conjugateHook (n+2) 0 (by omega) ∨
      partitionDiagram q = μ := by
  have base : (partitionDiagram (flatPartition hn)).rowLen 0 = n := by
    rw [flatPartition,partition_transpose,rowLen_transpose,column_height,Nat.sub_zero]
  have low : (partitionDiagram (flatPartition hn)).rowLen 1 = 0 :=
    rowLen_zero_of_height_le _ (flat_height hn).le
  rw [interlacedBy_iff] at pieri
  have H := (pieri 0).2
  rw [base,rowLen_transpose] at H
  have W : (partitionDiagram q).rowLen 0 ≤ 2 := by
    by_contra! h
    have B := mem_iff_lt_colLen.mp (show (0,2) ∈ partitionDiagram q from mem_iff_lt_rowLen.mpr h)
    have U := (pieri 1).1
    rw [rowLen_transpose,low] at U
    exact (not_lt.mpr U) B
  have C : (partitionDiagram q).card = n+2 := card_ofPartition q
  have J := two_cols W
  by_cases one : (partitionDiagram q).colLen 0 = n+1
  · left
    apply partitionDiagram_injective
    apply thin_eq W
    · rw [column_width]
    · rw [C];exact (card_ofPartition _).symm
    rw [column_height];omega
  by_cases zero : (partitionDiagram q).colLen 0 = n+2
  · right;left
    apply partitionDiagram_injective
    apply thin_eq W
    · rw [column_width];omega
    · rw [C];exact (card_ofPartition _).symm
    rw [column_height];omega
  exact Or.inr (Or.inr (thin_eq W w (C.trans sz.symm) (by omega)))

theorem pair_width_positive {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (hn : 0 < n) (p : Bool)
    (S : Finset (Nat.Partition n)) (count : α.colLen 0 < S.card)
    (good : ∀ b ∈ S, GoodPair α b)
    {r : Nat.Partition (n+2)} (w : (partitionDiagram r).rowLen 0 ≤ 2)
    (h : (partitionDiagram r).colLen 0 = n) :
    0 < signedMultiplicity a (partitionTableau r) p := by
  by_contra! miss
  let m (q : Nat.Partition (n+2)) := signedMultiplicity a (partitionTableau q) p
  let q₁ := conjugateHook (n+2) 1 (by omega)
  let q₀ := conjugateHook (n+2) 0 (by omega)
  have bound : m q₁ + m q₀ ≤ α.colLen 0 := point_upper (n:=n+1) a ha (by omega) p
  have test := pair_floor a ha true p S good
  rw [pair_all_coefficients hn,Complex.re_sum] at test
  have le : (S.card:ℝ) ≤ (m q₁:ℝ) + m q₀ := by
    apply test.trans
    have H : (m q₁:ℝ) + m q₀ = ∑ q : Nat.Partition (n+2),
        ((if q=q₁ then (m q₁:ℝ) else 0) + (if q=q₀ then (m q₀:ℝ) else 0)) := by
      rw [sum_add_distrib]
      simp
    rw [H]
    apply sum_le_sum
    intro q _
    split
    · rename_i hit
      have cases : q=q₁ ∨ q=q₀ ∨ partitionDiagram q = partitionDiagram r :=
        two_col_cases hn q hit (card_ofPartition r) w h
      rw [Complex.natCast_re]
      change (m q:ℝ) ≤ _
      rcases cases with rfl|rfl|eq
      · rw [ite_eq_left rfl]
        apply le_add_of_nonneg_right
        split <;> positivity
      · rw [ite_eq_left rfl]
        apply le_add_of_nonneg_left
        split <;> positivity
      have E : q = r := partitionDiagram_injective eq
      have Z : m q = 0 := by rw [E];exact Nat.eq_zero_of_le_zero miss
      rw [Z,Nat.cast_zero]
      split_ifs <;> positivity
    rw [Complex.zero_re]
    split_ifs <;> positivity
  have : S.card ≤ m q₁ + m q₀ := by exact_mod_cast le
  omega

#print axioms pair_width_positive
end
end KiwiLean.S0047.CriticalHook
