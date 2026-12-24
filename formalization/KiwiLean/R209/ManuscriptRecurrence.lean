import KiwiLean.R209.LiteralIntervalStep
import KiwiLean.R209.IntervalConstants

/-!
# R209 §5.2: recurrence (6) for the actual concatenation

This module uses the literal template-block construction together
with its recursive-label, auxiliary-word, and table inputs. The result
is the very same invariant needed at the next construction stage.
The prime selection estimate (5) remains explicit.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- The actual parity-tagged recursive step preserves the manuscript's
density invariant. This is (6), not an existence theorem for the
recursive labels, auxiliary word, or template table. -/
theorem literal_taggedWord_interval_recurrence {p N k : ℕ} [Fact p.Prime]
    {T : Type*} [DecidableEq T]
    (labels : Fin N → BlockLabel p (2 ^ 30)) (indices : Fin N → T)
    (table : T → SlotTemplate p (p / (2 ^ 30)))
    (pLarge : 2 ^ 30 ≤ p)
    (primeScale : 1 / (p : ℝ) ^ (2 : ℕ) ≤ 32 * (k : ℝ) ^ (-2 / 3 : ℝ))
    (recursiveCap : WeakMatchingDensityCap (observeFinite (blockLabelCode ∘ labels)) N
      ((2 : ℝ) ^ (1600 : ℕ) * (((2 : ℝ) ^ (30 : ℕ)) * (p : ℝ) ^ (2 : ℕ)) ^ (-2 / 3 : ℝ)))
    (auxiliaryCap : AdjacentMatchingCap (observeFinite indices) N 1 (p ^ 2))
    (scoreCap : ℕ)
    (tableBound : ∀ u v : T, u ≠ v → templateScore (table u) (table v) ≤ scoreCap)
    (scoreBound : (scoreCap : ℝ) ≤ 8192 * ((p / (2 ^ 30) : ℕ) : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ)) :
    WeakMatchingDensityCap (observeFinite (taggedWord labels (fun j => table (indices j))))
      (N * (p / (2 ^ 30) * p)) ((2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ)) := by
  let t : ℕ := 2 ^ 30
  let b : ℕ := p / t
  let C := (2 : ℝ) ^ (1600 : ℕ)
  have tPositive : 0 < t := by dsimp [t]; norm_num
  have pPositiveNat := (Fact.out : Nat.Prime p).pos
  have pPositive : 0 < (p : ℝ) := by exact_mod_cast pPositiveNat
  have bPositiveNat : 0 < b := Nat.div_pos pLarge tPositive
  have bPositive : 0 < (b : ℝ) := by exact_mod_cast bPositiveNat
  have tCast : (t : ℝ) = (2 : ℝ) ^ (30 : ℕ) := by norm_num [t]
  have floorBound : (p : ℝ) ≤ 2 * (b : ℝ) * (t : ℝ) := by
    exact_mod_cast twice_floor_mul_ge (p := p) tPositive pLarge
  have recursiveNonnegative : 0 ≤ C *
      (((2 : ℝ) ^ (30 : ℕ)) * (p : ℝ) ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) := by
    dsimp [C]
    positivity
  have rateBound := interval_rate_le_manuscript pPositive bPositive (Nat.cast_nonneg k)
    (tCast ▸ floorBound) scoreBound primeScale
  intro lo hi hiIn pairs ordered valid
  have comparison := literal_taggedWord_interval_step labels indices table
    (Nat.mul_pos bPositiveNat pPositiveNat) _ recursiveNonnegative
    recursiveCap auxiliaryCap scoreCap tableBound hiIn ordered valid
  simp only [Nat.cast_mul] at comparison
  exact comparison.trans (mul_le_mul_of_nonneg_right rateBound (Nat.cast_nonneg _))

#print axioms literal_taggedWord_interval_recurrence

end KiwiLean.R209
