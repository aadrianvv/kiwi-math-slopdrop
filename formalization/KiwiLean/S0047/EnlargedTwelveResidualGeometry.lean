import KiwiLean.S0047.PartitionCodes

/-! The fourth-column obstruction at index twelve forces a large fifth
column. Keeping the *actual* first three heights, instead of replacing all
three by the fourth, supplies the five central marked tiles in all but
a short list of extremal headers. -/
namespace KiwiLean.S0047.TwelveResidual
open YoungDiagram Finset

private def right (μ : YoungDiagram) (j : ℕ) := μ.cells.filter (fun z => j ≤ z.2)

private theorem split (μ : YoungDiagram) (j : ℕ) :
    μ.card = (∑ i ∈ range j, μ.colLen i) + (right μ j).card := by
  let L := μ.cells.filter (fun z => z.2 < j)
  have f : ∀ z ∈ L, z.2 ∈ range j := fun z hz => mem_range.mpr (mem_filter.mp hz).2
  have E : L.card = ∑ i ∈ range j, μ.colLen i := by
    rw [card_eq_sum_card_fiberwise f]
    apply sum_congr rfl
    intro i hi
    rw [colLen_eq_card]
    congr 1
    ext z
    simp only [L, mem_filter, col]
    have := mem_range.mp hi
    grind
  rw [← E]
  simpa only [L, right, not_lt] using
    (card_filter_add_card_filter_not (s := μ.cells) (fun z => z.2 < j)).symm

private theorem right_bound (μ : YoungDiagram) (j : ℕ) (hj : 4 ≤ j)
    (wide : 4 ≤ μ.rowLen 1) (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22) :
    (right μ j).card ≤ 14 + (μ.colLen j - 2) * (μ.rowLen 1 - j) := by
  let A := ({0} : Finset ℕ) ×ˢ Ico 4 (μ.rowLen 0)
  let B := ({1} : Finset ℕ) ×ˢ Ico 4 (μ.rowLen 1)
  let C := Ico 2 (μ.colLen j) ×ˢ Ico j (μ.rowLen 1)
  have incl : right μ j ⊆ A ∪ B ∪ C := by
    rintro ⟨i,k⟩ h
    obtain ⟨hμ, hk⟩ := mem_filter.mp h
    change j ≤ k at hk
    have H := mem_iff_lt_rowLen.mp (show (i,k) ∈ μ from hμ)
    have G := mem_iff_lt_colLen.mp (show (i,k) ∈ μ from hμ)
    have D := μ.colLen_anti j k hk
    simp only [A, B, C, mem_union, mem_product, mem_singleton, mem_Ico]
    by_cases zero : i = 0
    · subst i
      omega
    by_cases one : i = 1
    · subst i
      omega
    have := μ.rowLen_anti 1 i (by omega)
    omega
  have bound := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le A B) C.card))
  simp only [A,B,C,card_product,card_singleton,one_mul,Nat.card_Ico] at bound
  have := μ.rowLen_anti 0 1 (by decide)
  omega

theorem height_bounds (μ : YoungDiagram) (r : ℕ)
    (area : μ.card = 78 + 2*r) (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22)
    (head : μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 ≤ 2*r+19)
    (lo : 9 ≤ μ.colLen 3) (hi : μ.colLen 3 ≤ 12) :
    78 + 2*r ≤ μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 + 7*μ.colLen 4 ∧
    6 ≤ μ.colLen 5 ∧ 6 ≤ μ.colLen 6 ∧ 3 ≤ μ.colLen 7 ∧ 1 ≤ μ.colLen 8 := by
  have wide : 4 ≤ μ.rowLen 1 := mem_iff_lt_rowLen.mp
    (show (1,3) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have A := split μ 4
  have B := split μ 6
  have C := split μ 7
  have D := split μ 8
  simp only [sum_range_succ,sum_range_zero,zero_add] at A B C D
  have upper (j : ℕ) (hj : 4 ≤ j) :
      (right μ j).card ≤ 14 + (μ.colLen j - 2) * (11 - j) := by
    have := μ.rowLen_anti 0 1 (by decide)
    exact (right_bound μ j hj wide cut).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have e := upper 4 (by decide)
  have f := upper 6 (by decide)
  have g := upper 7 (by decide)
  have h4 := μ.colLen_anti 3 4 (by decide)
  have h5 := μ.colLen_anti 4 5 (by decide)
  have h6 := μ.colLen_anti 5 6 (by decide)
  have h7 := μ.colLen_anti 6 7 (by decide)
  have pos : 0 < (right μ 8).card := by omega
  obtain ⟨⟨i,k⟩,h⟩ := card_pos.mp pos
  obtain ⟨hμ,hk⟩ := mem_filter.mp h
  have h8 := μ.colLen_anti 8 k hk
  have := mem_iff_lt_colLen.mp (show (i,k) ∈ μ from hμ)
  omega

theorem saturated_columns (μ : YoungDiagram)
    (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22) (v : μ.colLen 4 = 10)
    (mass : μ.card = μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 + 70) :
    μ.transpose.rowLens =
      [μ.colLen 0,μ.colLen 1,μ.colLen 2,μ.colLen 3,10,10,10,10,10,10,10] := by
  have wide : 4 ≤ μ.rowLen 1 := Nat.le_of_succ_le (mem_iff_lt_rowLen.mp
    (show (1,4) ∈ μ from mem_iff_lt_colLen.mpr (by omega)))
  have A := split μ 4
  simp only [sum_range_succ,sum_range_zero,zero_add] at A
  have B := right_bound μ 4 (by decide) wide cut
  rw [v] at B
  have := μ.rowLen_anti 0 1 (by decide)
  have width : μ.rowLen 0 = 11 := by omega
  have E : μ.transpose.rowLens =
      [μ.colLen 0,μ.colLen 1,μ.colLen 2,μ.colLen 3,μ.colLen 4,μ.colLen 5,μ.colLen 6,μ.colLen 7,
        μ.colLen 8,μ.colLen 9,μ.colLen 10] := by
    simp only [rowLens,colLen_transpose,width,show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide,
      List.map_cons,List.map_nil,rowLen_transpose]
  have F := μ.transpose.sum_rowLens_eq_card
  rw [E,card_transpose,mass] at F
  simp only [List.sum_cons,List.sum_nil] at F
  have h5 := μ.colLen_anti 4 5 (by decide)
  have h6 := μ.colLen_anti 5 6 (by decide)
  have h7 := μ.colLen_anti 6 7 (by decide)
  have h8 := μ.colLen_anti 7 8 (by decide)
  have h9 := μ.colLen_anti 8 9 (by decide)
  have h10 := μ.colLen_anti 9 10 (by decide)
  rw [E]
  simp only [List.cons.injEq, true_and, and_true]
  omega

#print axioms height_bounds
#print axioms saturated_columns
end KiwiLean.S0047.TwelveResidual
