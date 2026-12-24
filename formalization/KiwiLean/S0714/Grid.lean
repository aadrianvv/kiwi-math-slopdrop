module

public import KiwiLean.S0714.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace KiwiLean.S0714

abbrev Grid (d N : ℕ) := Fin d → Fin N

noncomputable section

set_option linter.style.haveILetI false

@[instance_reducible] noncomputable def coordOrder (d N : ℕ) (i : Fin d) : LinearOrder (Grid d N) :=
  LinearOrder.lift'
    (fun w => (toLex (w i, toLex w) : Fin N ×ₗ Lex (Grid d N))) (by
      intro a b hab
      have h := congrArg ofLex hab
      exact toLex.injective (congrArg Prod.snd h))

theorem coordOrder_monotone {d N : ℕ} {i : Fin d} {a b : Grid d N} (hab : a ≤ b) :
    @LE.le (Grid d N) (coordOrder d N i).toLE a b := by
  change toLex (a i, toLex a) ≤ toLex (b i, toLex b)
  rw [Prod.Lex.toLex_le_toLex]
  rcases (hab i).eq_or_lt with hi | hi
  · exact Or.inr ⟨hi, Pi.toLex_monotone hab⟩
  · exact Or.inl hi

theorem coordOrder_lt_of_coord_lt {d N : ℕ} {i : Fin d} {a b : Grid d N}
    (hab : a i < b i) : @LT.lt (Grid d N) (coordOrder d N i).toLT a b := by
  change toLex (a i, toLex a) < toLex (b i, toLex b)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hab

noncomputable def gridRank (d N : ℕ) (i : Fin d) (w : Grid d N) : ℕ :=
  letI := coordOrder d N i
  rank w

theorem gridRank_injective (d N : ℕ) (i : Fin d) :
    Function.Injective (gridRank d N i) := by
  letI := coordOrder d N i
  exact rank_injective

theorem gridRank_mono {d N : ℕ} {i : Fin d} {a b : Grid d N} (hab : a ≤ b) :
    gridRank d N i a ≤ gridRank d N i b := by
  letI := coordOrder d N i
  exact rank_mono (coordOrder_monotone hab)

theorem gridRank_lt_of_coord_lt {d N : ℕ} {i : Fin d} {a b : Grid d N}
    (hab : a i < b i) : gridRank d N i a < gridRank d N i b := by
  letI := coordOrder d N i
  exact rank_strictMono (coordOrder_lt_of_coord_lt hab)

theorem gridRank_strictMono {d N : ℕ} {i : Fin d} {a b : Grid d N} (hab : a < b) :
    gridRank d N i a < gridRank d N i b := by
  have hle := gridRank_mono (i := i) hab.le
  have hne : gridRank d N i a ≠ gridRank d N i b := by
    intro h
    exact hab.ne (gridRank_injective d N i h)
  exact lt_of_le_of_ne hle hne

theorem gridRank_lt (d N : ℕ) (i : Fin d) (w : Grid d N) :
    gridRank d N i w < Fintype.card (Grid d N) := by
  letI := coordOrder d N i
  exact rank_lt w

noncomputable def gridOrder (d N : ℕ) (i : Fin d) : RankedOrder (Grid d N) :=
  RankedOrder.ofInjective (gridRank d N i) (gridRank_injective d N i)

theorem gridRealizer (d N : ℕ) :
    IsRealizer (· ≤ ·) (gridOrder d N) := by
  refine ⟨?_, ?_⟩
  · intro i a b hab
    exact gridRank_mono hab
  · intro a b hab i
    by_contra! hi
    have hr := gridRank_lt_of_coord_lt hi
    have h := hab i
    change gridRank d N i a ≤ gridRank d N i b at h
    exact (not_le_of_gt hr) h

theorem card_grid (d N : ℕ) : Fintype.card (Grid d N) = N ^ d := by
  simp [Grid]

end

end KiwiLean.S0714
