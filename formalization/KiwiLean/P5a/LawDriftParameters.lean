module

public import KiwiLean.P5a.LawDriftGrid
import Mathlib.Tactic.FieldSimp

/-! # Uniform cutoffs for all active dyadic splits -/

@[expose] public section
namespace KiwiLean.P5a.Query

open Real Filter Iteration

/-- One pair of constants suffices for every active node, independently of
the width of the initial forest. -/
structure SplitParameters (ε d : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  cutoff : 5 ≤ d
  balance : balanceThreshold 360000000 ε ≤ d
  gain : 2 ≤ d * (√ε / 384)
  cost : 4 * (9 * ε ^ 2) ≤ √ε / 384
  regime : ∀ D : ℝ, d ≤ D → ∀ k m a : ℕ, 1 ≤ a → (m : ℝ) = D * k * a →
    D ^ (2 / 5 : ℝ) ≤ k → (k : ℝ) < 2 * D ^ (2 / 5 : ℝ) →
    (∃ j : ℕ, k = 2 ^ j) → Regime D k m a (rounds D) (ε * D ^ (-1 / 3 : ℝ))

theorem exists_splitParameters : ∃ ε d : ℝ, SplitParameters ε d := by
  obtain ⟨ε, d₀, hε, hsmall, hd₀, hb, _, _, hg, hc, _⟩ :=
    exists_balance_parameters 360000000 (show (0 : ℝ) < 1 by norm_num) (fun _ => 5)
  obtain ⟨d₁, hr⟩ := eventually_atTop.1 (eventually_regime hε hsmall)
  refine ⟨ε, max d₀ d₁, hε, hsmall, hd₀.trans (le_max_left _ _),
    hb.trans (le_max_left _ _), hg.trans ?_, hc, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact fun D hD => hr D ((le_max_right _ _).trans hD)

theorem SplitParameters.dyadic {ε d : ℝ} (p : SplitParameters ε d) {j r m : ℕ}
    (hd : d ≤ density (j + r) m)
    (hk : density (j + r) m ^ (2 / 5 : ℝ) ≤ (2 : ℝ) ^ j)
    (hk' : (2 : ℝ) ^ j < 2 * density (j + r) m ^ (2 / 5 : ℝ)) :
    Regime (density (j + r) m) (2 ^ j) m (2 ^ r) (rounds (density (j + r) m))
      (ε * density (j + r) m ^ (-1 / 3 : ℝ)) := by
  apply p.regime _ hd _ _ _ (Nat.one_le_pow _ _ (by norm_num)) _ _ _ ⟨j, rfl⟩
  · unfold density
    push_cast
    rw [pow_add]
    field_simp
  · simpa using hk
  · simpa using hk'

open MeasureTheory ProbabilityTheory Finset

/-- A realization of the independent grid for which the parent score
dominates the expected child scores, all measured per unit width. -/
structure ScoredArray {D δ : ℝ} {k m a h : ℕ} (w : Regime D k m a h δ)
    (s : ℝ) (T : ℕ → ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  Z : Grid → Ω → ℕ
  indep : iIndepFun Z μ
  meas : ∀ p, Measurable (Z p)
  law : ∀ p l, μ.real {ω | Z p ω = l} = generationMass a l
  score : (∫ ω, (∑ i ∈ range k, T (w.window.child (threshold k m) (array Z ω) i)) /
      (k : ℝ) ∂μ) ≤ s

/-- A sum of ordinary child scores is normalized by the total width.
The outer integral thus averages one per-width score per child. -/
theorem normalize_split_score {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℕ → ℕ} {k a : ℕ} {T : ℕ → ℝ} {s : ℝ}
    (hs : (∫ ω, ∑ i ∈ range k, T (Y ω i) ∂μ) ≤ s) :
    (∫ ω, (∑ i ∈ range k, T (Y ω i) / a) / (k : ℝ) ∂μ) ≤ s / (k * (a : ℝ)) := by
  simp_rw [← sum_div, div_div]
  rw [integral_div, mul_comm (a : ℝ) k]
  exact div_le_div_of_nonneg_right hs (by positivity)

/-- The two remaining score inequalities. The realizations may depend on
the current split, so they need not live on a common probability space. -/
structure SplitComparison (W : ℝ) (S : ℕ → ℕ → ℝ) : Prop where
  roots : ∀ n m, (2 : ℝ) ^ n ≤ W → density n m ≤ 2 * (log W) ^ (3 / 2 : ℝ) →
    density n m ≤ S n m
  arrays : ∀ j r m, (2 : ℝ) ^ (j + r) ≤ W → √W < (2 : ℝ) ^ (j + r) →
    5 ≤ density (j + r) m → density (j + r) m < (log W) ^ (3 / 2 : ℝ) →
    ∀ {h : ℕ} {δ : ℝ} (w : Regime (density (j + r) m) (2 ^ j) m (2 ^ r) h δ),
      Nonempty (ScoredArray w (S (j + r) m) (S r))

/-- Convert ordinary scores indexed by widths to the normalized scores
indexed by exponents used in the dyadic induction. -/
noncomputable def dyadicScore (F : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  F (2 ^ n) m / (2 : ℝ) ^ n

theorem scoredArray_of_total {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Grid → Ω → ℕ} {D δ : ℝ} {k m a h j r : ℕ} (w : Regime D k m a h δ)
    (hj : k = 2 ^ j) (hr : a = 2 ^ r) {F : ℕ → ℕ → ℝ}
    (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p l, μ.real {ω | Z p ω = l} = generationMass a l)
    (hs : (∫ ω, ∑ i ∈ range k,
      F a (w.window.child (threshold k m) (array Z ω) i) ∂μ) ≤ F (k * a) m) :
    Nonempty (ScoredArray w (dyadicScore F (j + r) m) (dyadicScore F r)) := by
  refine ⟨⟨Ω, μ, Z, hz, hm, hl, ?_⟩⟩
  have he := normalize_split_score (a := a) (Y := fun ω =>
    w.window.child (threshold k m) (array Z ω)) (T := F a) hs
  simpa [dyadicScore, hj, hr, pow_add] using he

theorem density_le_dyadicScore {F : ℕ → ℕ → ℝ}
    (h : ∀ a m : ℕ, 0 < a → (m : ℝ) ≤ F a m) (n m : ℕ) :
    density n m ≤ dyadicScore F n m :=
  div_le_div_of_nonneg_right (h (2 ^ n) m (by positivity)) (by positivity)

end KiwiLean.P5a.Query
