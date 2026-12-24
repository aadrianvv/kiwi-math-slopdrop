module

public import KiwiLean.S0714.Cardinality
public import KiwiLean.S0714.Diamond

@[expose] public section

namespace KiwiLean.S0714

open Elem Relation

noncomputable section

theorem le_of_hasRealizer_pos (d : ℕ) (hd : 0 < d) {k : ℕ}
    (h : HasRealizer (· ≤ ·) k (V := Elem (Grid d (gridN d)))) : d + 2 ≤ k := by
  cases d with
  | zero => omega
  | succ n => exact le_of_hasRealizer n h

theorem isDimension_grid (d : ℕ) (hd : 0 < d) :
    IsDimension (· ≤ ·) (d + 2) (V := Elem (Grid d (gridN d))) := by
  refine ⟨hasRealizer_upper d (gridN d) hd, ?_⟩
  intro k hk
  exact le_of_hasRealizer_pos d hd hk

theorem card_elem_grid (d N : ℕ) :
    Fintype.card (Elem (Grid d N)) = 4 * N ^ d := by
  rw [Elem.card, card_grid]

theorem card_elem_gridN (d : ℕ) :
    Fintype.card (Elem (Grid d (gridN d))) = 4 * (4 * d ^ 2 + 7) ^ d := by
  simpa [gridN] using card_elem_grid d (gridN d)

theorem s0714_ranked_closure (d : ℕ) (hd : 2 ≤ d) :
    BlockDimensionLe (Elem (Grid d (gridN d))) d ∧
      IsDimension (· ≤ ·) (d + 2) (V := Elem (Grid d (gridN d))) ∧
      Fintype.card (Elem (Grid d (gridN d))) = 4 * (4 * d ^ 2 + 7) ^ d := by
  have hdpos : 0 < d := by omega
  exact ⟨blockDimensionLe_grid d (gridN d) hd,
    isDimension_grid d hdpos, card_elem_gridN d⟩

end

end KiwiLean.S0714
