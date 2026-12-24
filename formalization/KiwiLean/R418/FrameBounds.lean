import KiwiLean.R418.NormalizedOrbitBounds
import KiwiLean.R418.LabelledFrame

/-! The quantitative endpoints of the finite anchor-frame construction.
The width `b` is fixed in the number of copies. No finite global code,
interpolation, entropy, or orbit-count inequality is taken as an input. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal

variable {α G : Type*} [Group G] [MulAction G α] [Infinite α]

private lemma shuffle_size_eq (n b k : ℕ) : shuffleSize n b k = b+(k+1)+k*n := by
  unfold shuffleSize; ring

/-- The unlabelled half of the patch bound from actual, independently
populated frames with a uniformly bounded number of permanent pads. -/
theorem set_patch_bound_of_frames [DecidableEq α] (oligo : ∀ m : ℕ, Finite (SetOrbits G α m))
    {n : ℕ} (hn : 0 < n) (b t : ℕ)
    (frames : ∀ k : ℕ, 0 < k → Nonempty (SetShuffleFrame G α n b k t))
    (hfin : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ) ≤ markerEntropy n * ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply set_patch_bound_of_shuffle oligo _ hn b _ hfin
  intro k hk
  let : Finite (SetOrbits G α (b+(k+1)+k*n)) := oligo _
  rw [shuffle_size_eq]
  change (t:ℝ)^k ≤ (Nat.card (SetOrbits G α (b+(k+1)+k*n)) : ℝ) * ((b+(k+1)+k*n : ℕ):ℝ)^b *
    ((b+(k+1)+k*n).choose (k+1):ℝ)
  exact_mod_cast set_shuffle_count (frames k hk).some

/-- The labelled half, with precisely the factorial normalization of the
original orbit space. The permanent padding width may depend on `n` and
on the finite collection of representatives, but not on `k`. -/
theorem tuple_patch_bound_of_frames (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m))
    {n : ℕ} (hn : 0 < n) (b t : ℕ)
    (frames : ∀ k : ℕ, 0 < k → Nonempty (TupleShuffleFrame G α n b k t))
    (hfin : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ)/(n.factorial:ℝ) ≤ markerEntropy n *
      ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply tuple_patch_bound_of_shuffle oligo (by positivity) hn b _ hfin
  intro k hk
  let : Finite (TupleOrbits G α (b+(k+1)+k*n)) := oligo _
  have hpos : (0:ℝ) < (n.factorial:ℝ)^k := pow_pos (by exact_mod_cast Nat.factorial_pos n) k
  rw [shuffle_size_eq,div_pow,← mul_div_assoc,div_le_iff₀ hpos]
  exact_mod_cast tuple_shuffle_count (frames k hk).some

end KiwiLean.R418
