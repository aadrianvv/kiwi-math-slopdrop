module

public import KiwiLean.P5a.MovingPiecesVariance

/-!
# Reindexing the moving-target comparison

The quotient and remainder recover a parent and a piece from their
joint scan index. Partitioning each parent mass over its own pieces
reduces the discrepancy to the sum of absolute errors within pieces.
-/

@[expose] public section
namespace KiwiLean.P5a.MovingPieces

open Finset

theorem sum_range_div_mod {q N : ℕ} (hq : 0 < q) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (N*q), f (i/q) (i%q) = ∑ p ∈ range N, ∑ r ∈ range q, f p r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have h := mem_range.mp hr
    rw [Nat.add_comm (N*q) r, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem enlarged_abs_le (K : ℝ → ℝ) (R : ℕ → ℝ) (a : ℤ)
    {m j u v : ℕ} (_hj : j ≤ m) (hu : u ≤ v) (U : ℕ → ℝ) (hU : ∀ t ∈ Ico u v, (a : ℝ) ≤ U t) :
    |enlargedMass K R a (2^(m-j)) (2^j) u v U - parentMass K R a m u v| ≤
    ∑ r ∈ range (2^j), |∑ t ∈ piece a (2^(m-j)) (2^j) u v U r,
      (blockClock K (enlarged a (2^(m-j)) (2^j) r) (R t) -
        blockClock K (Ico a (a+2^m)) (R t))| := by
  unfold enlargedMass parentMass
  rw [← sum_pieces hu (by positivity : 0 < 2^j) hU (2^(m-j))
        (fun t => blockClock K (Ico a (a+2^m)) (R t))]
  simp_rw [sum_sub_distrib]
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end KiwiLean.P5a.MovingPieces
