module

public import KiwiLean.P5a.LawDriftParameters
public import KiwiLean.P5a.Loss

/-! # Deriving the dyadic iteration from score comparisons alone -/

@[expose] public section
namespace KiwiLean.P5a.Query

open Real MeasureTheory ProbabilityTheory Finset Iteration

variable {W ε d : ℝ} {S : ℕ → ℕ → ℝ}

/-- With an independent-array realization of the score comparison, all
the local hypotheses of the dyadic iteration follow. -/
theorem SplitComparison.localBounds
    (c : SplitComparison W S) (p : SplitParameters ε d) :
    LocalBounds d (√ε / 384) (9 * ε ^ 2) 1000 W S := by
  refine ⟨c.roots, ?_⟩
  intro j r m hw hw' hd hcap hk hk'
  have h5 := p.cutoff.trans hd
  have w := p.dyadic hd hk hk'
  obtain ⟨A⟩ := c.arrays j r m hw hw' h5 hcap w
  let _ := A.space
  have : IsProbabilityMeasure A.μ := A.indep.isProbabilityMeasure
  exact w.localLaw_of_mean p.pos rfl (p.balance.trans hd) h5 (by simpa using hk)
    (by simpa using hk') rfl rfl A.indep A.meas A.law
    (w.mean (by linarith only [h5]) A.indep A.meas A.law) A.score

/-- Lower bound for expected normalized score at the prescribed root count. -/
theorem SplitComparison.lower {N : ℕ}
    (c : SplitComparison ((2 : ℝ) ^ N) S) (p : SplitParameters ε d)
    (hW : 4096 ≤ (2 : ℝ) ^ N)
    (hlarge : 4 * d + 1 ≤ 2 * (log ((2 : ℝ) ^ N)) ^ (3 / 2 : ℝ)) :
    gain (min 1 (√ε / 384 / (2 * 1000))) * (log ((2 : ℝ) ^ N)) ^ (3 / 2 : ℝ) ≤
      S N (⌈4 * d⌉₊ * 2 ^ N) := by
  have := p.pos
  exact (c.localBounds p).lower (by linarith only [p.cutoff]) (by positivity)
    p.gain p.cost (by norm_num) hW hlarge

open Filter

/-- Uniformity in the score function allows a different cap at each root
width. Both the initial root multiple and the gain are independent of it. -/
theorem eventually_split_lower :
    ∃ b : ℕ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ S : ℕ → ℕ → ℝ,
      SplitComparison ((2 : ℝ) ^ N) S →
      c * (log ((2 : ℝ) ^ N)) ^ (3 / 2 : ℝ) ≤ S N (b * 2 ^ N) := by
  obtain ⟨ε, d, p⟩ := exists_splitParameters
  have hd : 0 < d := by linarith only [p.cutoff]
  have hε := p.pos
  refine ⟨⌈4 * d⌉₊, Nat.ceil_pos.mpr (by positivity),
    gain (min 1 (√ε / 384 / (2 * 1000))), gain_pos (by positivity), ?_⟩
  have hw := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hl := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    (Real.tendsto_log_atTop.comp hw)
  filter_upwards [hw.eventually_ge_atTop 4096, hl.eventually_ge_atTop ((4 * d + 1) / 2)]
    with N hW hL
  intro S c
  apply c.lower p hW
  rw [mul_comm (2 : ℝ)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hL

end KiwiLean.P5a.Query
