module

public import KiwiLean.P5a.Iteration
public import KiwiLean.P5a.Drift

/-!
# Dyadic widths in the forest iteration

Here the state consists of an integer root count and a width `2^n`. A local
split law consists of estimates for the uniform child and the inequality
for expected score furnished by concatenation. The law need only be given
for the least dyadic branching factor at least `D^(2/5)`.
-/

@[expose] public section

namespace KiwiLean.P5a.Iteration

open Real

variable {d A B C W D : ℝ}

/-- Density of `m` roots at width `2^n`. -/
noncomputable def density (n m : ℕ) : ℝ := m / (2 : ℝ)^n

private theorem log_bound (hW : 4096 ≤ W) : 2 * log W ≤ √W := by
  have hw : 0 < W := by linarith
  have h₁ : 64 ≤ √W := by
    have h := Real.sqrt_le_sqrt hW
    rw [show (4096 : ℝ) = 64^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have h₂ : 8 ≤ √√W := by
    have h := Real.sqrt_le_sqrt h₁
    rw [show (64 : ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have h := Real.log_le_sub_one_of_pos (show 0 < √√W by positivity)
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hw.le] at h
  nlinarith [Real.sq_sqrt (Real.sqrt_nonneg W)]

/-- An active node admits the required split into `2^j` pieces of width
`2^r`. In particular the reduction in the exponent of the width is strict. -/
theorem legal_split {n : ℕ} (hW : 4096 ≤ W) (hD : 1 < D)
    (hcap : D < (log W) ^ (3 / 2 : ℝ)) (hw : √W < (2 : ℝ)^n) :
    ∃ j r : ℕ, n = j + r ∧ r < n ∧
      D ^ (2 / 5 : ℝ) ≤ (2 : ℝ)^j ∧ (2 : ℝ)^j < 2 * D ^ (2 / 5 : ℝ) := by
  have h₁ := Real.one_lt_rpow hD (show (0 : ℝ) < 2 / 5 by norm_num)
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near h₁.le (show (1 : ℝ) < 2 by norm_num)
  have hex : ∃ j : ℕ, D ^ (2 / 5 : ℝ) ≤ (2 : ℝ)^j ∧ (2 : ℝ)^j < 2 * D ^ (2 / 5 : ℝ) := by
    rcases hi.eq_or_lt with he | he
    · exact ⟨i, he.ge, by linarith⟩
    · exact ⟨i + 1, hi'.le, by rw [pow_succ]; linarith⟩
  obtain ⟨j, hj, hj'⟩ := hex
  have hjpos : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hj; linarith)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ W)
  have hsmall : D ^ (2 / 5 : ℝ) ≤ log W := by
    have h := Real.rpow_le_rpow (by linarith) hcap.le (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    rw [← Real.rpow_mul hlog, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at h
    exact (Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num : (2 / 5 : ℝ) ≤ 2 / 3)).trans h
  have hjn : j < n := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (by linarith [log_bound hW] : (2 : ℝ)^j < 2^n)
  exact ⟨j, n - j, by omega, by omega, hj, hj'⟩

/-- One-step estimates for a parent with density `D` and normalized score
`s`. The child width is `2^r`, the branching factor is `2^j`, and `T` is the
normalized child score as a function of the number of roots. -/
structure LocalLaw (A B C D s : ℝ) (j r : ℕ) (T : ℕ → ℝ) where
  ι : Type
  [finite : Fintype ι]
  p : ι → ℝ
  roots : ι → ℕ
  rounds : ℝ
  rounds_one : 1 ≤ rounds
  rounds_log : log ((2 : ℝ)^j) ≤ C * rounds
  prob : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  support : ∀ i, density r (roots i) = 0 ∨ D / 2 ≤ density r (roots i)
  cap : ∀ i, density r (roots i) ≤ 2 * D
  mean : A * D ^ (1 / 3 : ℝ) * rounds ≤ ∑ i, p i * (density r (roots i) - D)
  variance : (∑ i, p i * (density r (roots i) - D)^2) ≤ B * D ^ (4 / 3 : ℝ) * rounds
  failure : (∑ i, p i * (if density r (roots i) = 0 then 1 else 0)) ≤ 1 / D^20
  score : (∑ i, p i * T (roots i)) ≤ s

/-- The hypotheses on the expected score per unit width. Only the root
bound and one-step estimates are required, at widths up to `W`. -/
structure LocalBounds (d A B C W : ℝ) (S : ℕ → ℕ → ℝ) : Prop where
  roots : ∀ n m, (2 : ℝ)^n ≤ W → density n m ≤ 2 * (log W) ^ (3 / 2 : ℝ) →
    density n m ≤ S n m
  active : ∀ j r m, (2 : ℝ)^(j + r) ≤ W → √W < (2 : ℝ)^(j + r) →
    d ≤ density (j + r) m → density (j + r) m < (log W) ^ (3 / 2 : ℝ) →
    density (j + r) m ^ (2 / 5 : ℝ) ≤ (2 : ℝ)^j →
    (2 : ℝ)^j < 2 * density (j + r) m ^ (2 / 5 : ℝ) →
    Nonempty (LocalLaw A B C (density (j + r) m) (S (j + r) m) j r (S r))

variable {S : ℕ → ℕ → ℝ}

/-- Construct a finite splitting tree from local estimates, with the mean
terminal density dominated by the given normalized expected score. -/
theorem LocalBounds.tree (loc : LocalBounds d A B C W S)
    (hd : 1 < d) (hA : 0 < A) (hda : 2 ≤ d * A) (hB : 4 * B ≤ A)
    (hC : 0 < C) (hW : 4096 ≤ W)
    (n m : ℕ) (hn : (2 : ℝ)^n ≤ W) (hcap : density n m ≤ 2 * (log W) ^ (3 / 2 : ℝ)) :
    ∃ F, Iteration d (min 1 (A / (2 * C))) W ((2 : ℝ)^n) (density n m) F ∧ F ≤ S n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hs : density n m < d ∨ (log W) ^ (3 / 2 : ℝ) ≤ density n m ∨ (2 : ℝ)^n ≤ √W
    · exact ⟨_, .freeze (by positivity) (by unfold density; positivity) hs, loc.roots n m hn hcap⟩
    push Not at hs
    obtain ⟨h₁, h₂, h₃⟩ := hs
    obtain ⟨j, r, rfl, hr, hj, hj'⟩ := legal_split hW (hd.trans_le h₁) h₂ h₃
    obtain ⟨law⟩ := loc.active j r m hn h₃ h₁ h₂ hj hj'
    let inst := law.finite
    have hrW : (2 : ℝ)^r ≤ W := le_trans
      ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hr.le) hn
    choose F ht hF using fun i => ih r hr (law.roots i) hrW
      ((law.cap i).trans (by linarith))
    obtain ⟨drift, inv⟩ := sharp_split_drift law.p (fun i => density r (law.roots i))
      hd.le h₁ hA hda hB law.rounds_one hC law.rounds_log law.prob law.total law.support
      law.mean law.variance law.failure
    refine ⟨∑ i, law.p i * F i, ?_, le_trans ?_ law.score⟩
    · rw [pow_add]
      exact .split (by positivity) (one_le_pow₀ (by norm_num)) h₁ h₂ law.prob law.total
        law.cap (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.log_nonneg (one_le_pow₀ (by norm_num))))) drift) inv ht
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i) (law.prob i)

/-- A tree starting from the standard integer root count. -/
theorem LocalBounds.root_tree {N : ℕ} (loc : LocalBounds d A B C ((2 : ℝ)^N) S)
    (hd : 1 < d) (hA : 0 < A) (hda : 2 ≤ d * A) (hB : 4 * B ≤ A) (hC : 0 < C)
    (hW : 4096 ≤ (2 : ℝ)^N)
    (hlarge : 4 * d + 1 ≤ 2 * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ)) :
    ∃ F, Iteration d (min 1 (A / (2 * C))) ((2 : ℝ)^N) ((2 : ℝ)^N) ⌈4 * d⌉₊ F ∧
      F ≤ S N (⌈4 * d⌉₊ * 2^N) := by
  have he : density N (⌈4 * d⌉₊ * 2^N) = ⌈4 * d⌉₊ := by
    unfold density
    push_cast
    rw [mul_div_cancel_right₀ _ (by positivity)]
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * d)
  obtain ⟨F, ht, hF⟩ := loc.tree hd hA hda hB hC hW N (⌈4 * d⌉₊ * 2^N) le_rfl
    (he.le.trans (hc.le.trans hlarge))
  rw [he] at ht
  exact ⟨F, ht, hF⟩

/-- The local hypotheses imply the sharp lower bound at the prescribed
integer root count `⌈4d⌉₊ * 2^N`. -/
theorem LocalBounds.lower {N : ℕ} (loc : LocalBounds d A B C ((2 : ℝ)^N) S)
    (hd : 1 < d) (hA : 0 < A) (hda : 2 ≤ d * A) (hB : 4 * B ≤ A) (hC : 0 < C)
    (hW : 4096 ≤ (2 : ℝ)^N)
    (hlarge : 4 * d + 1 ≤ 2 * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ)) :
    gain (min 1 (A / (2 * C))) * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ) ≤
      S N (⌈4 * d⌉₊ * 2^N) := by
  obtain ⟨F, ht, hF⟩ := loc.root_tree hd hA hda hB hC hW hlarge
  exact (ht.lower (by linarith) (by positivity) (min_le_left _ _) (by linarith)
    (Nat.le_ceil _)).trans hF

/-- Positive probability for a capped score per unit width, under the same
local hypotheses. -/
theorem LocalBounds.tail {N : ℕ} (loc : LocalBounds d A B C ((2 : ℝ)^N) S)
    (hd : 1 < d) (hA : 0 < A) (hda : 2 ≤ d * A) (hB : 4 * B ≤ A) (hC : 0 < C)
    (hW : 4096 ≤ (2 : ℝ)^N)
    (hlarge : 4 * d + 1 ≤ 2 * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ))
    {Ω : Type*} [Fintype Ω] (q Z : Ω → ℝ) (hq : ∀ i, 0 ≤ q i) (hone : ∑ i, q i = 1)
    (hcap : ∀ i, Z i ≤ 2 * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ))
    (hmean : S N (⌈4 * d⌉₊ * 2^N) ≤ ∑ i, q i * Z i) :
    gain (min 1 (A / (2 * C))) / 4 ≤ ∑ i,
      if gain (min 1 (A / (2 * C))) / 2 * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ) ≤ Z i
        then q i else 0 := by
  obtain ⟨F, ht, hF⟩ := loc.root_tree hd hA hda hB hC hW hlarge
  exact ht.tail (by linarith) (by positivity) (min_le_left _ _) (by linarith)
    (Nat.le_ceil _) q Z hq hone hcap (hF.trans hmean)

end KiwiLean.P5a.Iteration
