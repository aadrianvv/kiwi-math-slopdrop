import KiwiLean.R209.LiteralIntervalStep
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# R209 §5: start of induction and taking the requested prefix

For a small alphabet the monotone rank \(i+j\) pays for the whole
matching. At a recursive stage we concatenate the least number of
full blocks sufficient for the desired length and take the actual
prefix. Neither operation changes the matching relation.
-/

set_option autoImplicit false

namespace KiwiLean.R209

set_option exponentiation.threshold 2048 in
/-- In the small-alphabet range the target density is at least two. -/
theorem two_le_manuscript_base_density {k : ℕ}
    (positive : 0 < k) (small : k ≤ (2 : ℕ) ^ 1600) :
    2 ≤ (2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ) := by
  let C := (2 : ℝ) ^ (1600 : ℕ)
  have kPositive : 0 < (k : ℝ) := Nat.cast_pos.mpr positive
  have atMostC : (k : ℝ) ≤ C := by
    change (k : ℝ) ≤ (2 : ℝ) ^ (1600 : ℕ)
    exact_mod_cast small
  have reciprocalMono : C ^ (-2 / 3 : ℝ) ≤ (k : ℝ) ^ (-2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos kPositive atMostC (by norm_num)
  have exactPower : C * C ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (1600 / 3 : ℝ) := by
    unfold C
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)) 1600 (-2 / 3),
      ← Real.rpow_natCast (2 : ℝ) 1600, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    congr 1
    norm_num
  calc
    (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (2 : ℝ) ^ (1600 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = C * C ^ (-2 / 3 : ℝ) := exactPower.symm
    _ ≤ C * (k : ℝ) ^ (-2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left reciprocalMono (pow_nonneg (by norm_num) _)

/-- The manuscript's base case, at every length and for every finite
word of alphabet size at most the base cutoff. -/
theorem small_alphabet_matching_density {k n : ℕ}
    (positive : 0 < k) (small : k ≤ (2 : ℕ) ^ 1600) (word : Fin n → Fin k) :
    WeakMatchingDensityCap (observeFinite word) n
      ((2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ)) := by
  have scale := two_le_manuscript_base_density positive small
  intro lo hi _ pairs ordered valid
  have size : (pairs.length : ℝ) ≤ 2 * ((hi - lo : ℕ) : ℝ) := by
    cases pairs with
    | nil => simp
    | cons u rest =>
      have uValid := valid u (List.mem_cons_self ..)
      have loLtHi := uValid.1.trans_lt uValid.2.2.1
      have bound := weakIncreasingPairs_length_lt_twice ordered loLtHi (fun q hq =>
        let ⟨low₁, low₂, hi₁, hi₂, _, _⟩ := valid q hq
        ⟨low₁, low₂, hi₁, hi₂⟩)
      exact_mod_cast bound.le
  exact size.trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _))

/-- A word's density bound restricts to any genuine prefix. The
matched endpoints lie inside the prefix, so their observations are
exactly the same symbols before and after restriction. -/
theorem WeakMatchingDensityCap.prefix {α : Type*} {m n : ℕ} {density : ℝ}
    (word : Fin n → α) (enough : m ≤ n)
    (cap : WeakMatchingDensityCap (observeFinite word) n density) :
    WeakMatchingDensityCap
      (observeFinite (fun i : Fin m => word ⟨i.val, i.isLt.trans_le enough⟩)) m density := by
  intro lo hi hiIn pairs ordered valid
  apply cap (hiIn.trans enough) pairs ordered
  intro q hq
  obtain ⟨lo₁, lo₂, hi₁, hi₂, different, equalSymbols⟩ := valid q hq
  have firstShort := hi₁.trans_le hiIn
  have secondShort := hi₂.trans_le hiIn
  have firstLong := firstShort.trans_le enough
  have secondLong := secondShort.trans_le enough
  exact ⟨lo₁, lo₂, hi₁, hi₂, different, by
    simpa only [observeFinite, dite_eq_left firstShort, dite_eq_left secondShort,
      dite_eq_left firstLong, dite_eq_left secondLong] using equalSymbols⟩

/-- The manuscript's \(N=\lceil n/L\rceil\) blocks suffice for the
requested prefix, and their number is at most the requested length. -/
theorem ceil_block_count_bounds {n L : ℕ} (lengthPositive : 0 < L) :
    n ≤ (n ⌈/⌉ L) * L ∧ n ⌈/⌉ L ≤ n := by
  constructor
  · rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul lengthPositive).mp le_rfl
  · apply (ceilDiv_le_iff_le_mul lengthPositive).mpr
    simpa using Nat.mul_le_mul_right n (Nat.succ_le_of_lt lengthPositive)

/-- The same density cap holds on the repository's literal
`taggedPrefix` after assembling the full tagged word. -/
theorem taggedPrefix_density_from_full {p t N n : ℕ} [Fact p.Prime] {density : ℝ}
    (labels : Fin N → BlockLabel p t) (templates : Fin N → SlotTemplate p (p / t))
    (enough : n ≤ N * (p / t * p))
    (cap : WeakMatchingDensityCap (observeFinite (taggedWord labels templates)) (N * (p / t * p)) density) :
    WeakMatchingDensityCap (observeFinite (taggedPrefix labels templates enough)) n density :=
  cap.prefix (taggedWord labels templates) enough

#print axioms two_le_manuscript_base_density
#print axioms small_alphabet_matching_density
#print axioms WeakMatchingDensityCap.prefix
#print axioms ceil_block_count_bounds
#print axioms taggedPrefix_density_from_full

end KiwiLean.R209
