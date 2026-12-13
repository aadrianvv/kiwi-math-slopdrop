module

public import KiwiLean.P5a.SignAverage
public import KiwiLean.P5a.ForestSplit
public import KiwiLean.P5a.LawDriftBounds
public import KiwiLean.P5a.ContourCutoff
public import KiwiLean.P5a.ForestCutoff
public import KiwiLean.P5a.SimpleScale
public import KiwiLean.P5a.SimpleParameters

/-!
# Sharp lower bound for simple symmetric walks

The expected capped score grows like the width times the three-halves
power of its log, at a constant multiple of the width in roots. Grow
the trees deeper before reading the excursions, to make the probability
of reaching the bottom small. The expected number of vertices up to that
depth then controls the required walk length.
-/
@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory Forest Real Finset Filter Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem Forest.sharp_lower :
    ∃ b : ℕ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (log ((2 : ℝ)^N)) ^ (3/2 : ℝ) * (2 : ℝ)^N ≤
        expected (2 * (log ((2 : ℝ)^N)) ^ (3/2 : ℝ)) (2^N) (b * 2^N) := by
  obtain ⟨b,hb,c,hc,h⟩ := Query.eventually_split_lower
  refine ⟨b,hb,c,hc,?_⟩
  filter_upwards [h] with N hN
  exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mp
    (hN _ (split_comparison (one_le_pow₀ (by norm_num))))

theorem SimpleWalk.forest_comparison (h : SimpleWalk X μ) {B : ℝ} (hB : 0 ≤ B)
    (a b m : ℕ) {n : ℕ} (hn : 0 < n) :
    expected B a m ≤ 2 * meanLis X μ n + a * B *
      ((m : ℝ) / (1 + (↑(a+b : ℕ) : ℝ)) + 2 * m * ((↑(a+b : ℕ) : ℝ)+1) / n) := by
  refine (expected_cutoff (b := b) (n := n) hB).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left (forest_cutoff _ _ hn) (by positivity)))
  let G := {f | generation (a+b) f = [] ∧ (contour f).length ≤ n}
  refine pmf_integral_le_of_finset _ (G.indicator (capped B a)) (C := a*B) ?_ ?_
  · intro f
    by_cases hf : f ∈ G
    · rw [Set.indicator_of_mem hf]
      exact ⟨by unfold capped; positivity,min_le_left _ _⟩
    rw [Set.indicator_of_notMem hf]
    exact ⟨le_rfl,by positivity⟩
  intro s hs
  have ht := signed_sum_mean (m := m) (n := n) (b := a+b) h a B (s.filter (· ∈ G))
    (fun f hf => forestLaw_length (hs f (mem_filter.mp hf).1))
    (fun _ hf => (mem_filter.mp hf).2.1) (fun _ hf => (mem_filter.mp hf).2.2)
  rw [sum_filter] at ht
  simpa only [Set.indicator, mul_ite, mul_zero] using ht

/-- For fair independent unit steps, the expected length of a longest
weakly increasing subsequence is at least c √n (log n)^(3/2). -/
theorem SimpleWalk.sharp_lower (h : SimpleWalk X μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * target n ≤ meanLis X μ n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨b,_,c,hc,hl⟩ := Forest.sharp_lower
  obtain ⟨J,L,hL,hp⟩ := simple_parameters b hc
  refine h.toIID.lower_of_dyadic (c := c/4) (by positivity) hL ?_
  filter_upwards [hl] with N hN
  have hg := log_nonneg (one_le_pow₀ (n := N) (by norm_num : (1 : ℝ) ≤ 2))
  have hm := h.forest_comparison (B := 2 * (log ((2 : ℝ)^N)) ^ (3/2 : ℝ))
    (by positivity) (2^N) (J*2^N) (b*2^N) (n := L*(2^N)^2) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hm
  exact simple_absorb hc (by positivity) (by positivity) (hp (2^N) (by positivity)) hN hm

end KiwiLean.P5a
