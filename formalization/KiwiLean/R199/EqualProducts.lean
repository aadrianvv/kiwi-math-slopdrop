import KiwiLean.R199.RealTransfer
import KiwiLean.R199.GSLargeMean

/-!
# Equal products of distinct factors: finite extremum and stability

The finite sandwich holds without analytic hypotheses. The two
named inputs of the final theorem are real-sign results of
Granville–Soundararajan: the endpoint with equality criterion and
the Euler-factor/profile approximation with terminal bounds.
Neither is asserted as an axiom here.
-/

namespace KiwiLean.R199

open Finset Filter
open scoped Classical symmDiff Topology
noncomputable section

/-- Maximum size under the equal-length condition. -/
def M (N : ℕ) := ((segment N).powerset.filter EqualLength).sup card

/-- Maximum size under the equal-parity condition. -/
def M₂ (N : ℕ) := ((segment N).powerset.filter EqualParity).sup card

theorem finite_chain (N : ℕ) :
    (extremizer N).card ≤ M N ∧ M N ≤ M₂ N ∧ M₂ N ≤ N := by
  constructor
  · exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr (extremizer_subset N), extremizer_equalLength N⟩)
  constructor
  · apply Finset.sup_le
    intro A h
    obtain ⟨sub, len⟩ := mem_filter.mp h
    exact le_sup (mem_filter.mpr ⟨sub, len.equalParity⟩)
  · apply Finset.sup_le
    intro A h
    exact (card_le_card (mem_powerset.mp (mem_filter.mp h).1)).trans_eq (card_segment N)

theorem maximum_parity (N : ℕ) :
    ∃ A ⊆ segment N, EqualParity A ∧ M₂ N = A.card := by
  have ne : ((segment N).powerset.filter EqualParity).Nonempty :=
    ⟨extremizer N, mem_filter.mpr ⟨mem_powerset.mpr (extremizer_subset N),
      (extremizer_equalLength N).equalParity⟩⟩
  obtain ⟨A, h, eq⟩ := Finset.exists_mem_eq_sup _ ne card
  obtain ⟨sub, par⟩ := mem_filter.mp h
  exact ⟨A, mem_powerset.mp sub, par, eq⟩

theorem RealInput.bounds (input : RealInput) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (alpha-ε)*N ≤ (extremizer N).card ∧ (M₂ N:ℝ) ≤ (alpha+ε)*N := by
  filter_upwards [input.lower ε pos, input.upper_parity pos] with N low high
  obtain ⟨A, sub, par, eq⟩ := maximum_parity N
  exact ⟨low, by rw [eq]; exact high A sub par⟩

theorem RealInput.limit (input : RealInput) (F : ℕ → ℕ)
    (bound : ∀ N, (extremizer N).card ≤ F N ∧ F N ≤ M₂ N) :
    Tendsto (fun N => (F N : ℝ)/N) atTop (𝓝 alpha) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [input.bounds (show 0 < ε/2 by positivity), eventually_gt_atTop 0]
    with N limits nz
  have np : 0 < (N:ℝ) := by exact_mod_cast nz
  have lo : alpha - ε/2 ≤ (F N:ℝ)/N :=
    (le_div_iff₀ np).mpr (limits.1.trans (Nat.cast_le.mpr (bound N).1))
  have hi : (F N:ℝ)/N ≤ alpha + ε/2 :=
    (div_le_iff₀ np).mpr ((Nat.cast_le.mpr (bound N).2).trans limits.2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Both distinct-subset extrema, the extremizing example, and
symmetric-difference stability for the weaker parity condition. -/
theorem erdos786_of_GS (hgs : GSCorollary) (happrox : GSMeanApproximation) :
    (∀ N : ℕ, (extremizer N).card ≤ M N ∧ M N ≤ M₂ N ∧ M₂ N ≤ N) ∧
    Tendsto (fun N => ((extremizer N).card : ℝ)/N) atTop (𝓝 alpha) ∧
    Tendsto (fun N => (M N : ℝ)/N) atTop (𝓝 alpha) ∧
    Tendsto (fun N => (M₂ N : ℝ)/N) atTop (𝓝 alpha) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A ⊆ segment N, EqualParity A → (alpha-δ)*N ≤ A.card →
        ((A ∆ extremizer N).card:ℝ) ≤ ε*N := by
  have input := realInput_of_GS hgs happrox
  have both (N : ℕ) := (finite_chain N).1.trans (finite_chain N).2.1
  refine ⟨finite_chain, input.limit (fun N => (extremizer N).card) (fun N => ⟨le_rfl, both N⟩),
    input.limit M (fun N => ⟨(finite_chain N).1, (finite_chain N).2.1⟩),
    input.limit M₂ (fun N => ⟨both N, le_rfl⟩), ?_⟩
  intro ε ep
  obtain ⟨δ, dp, stable⟩ := input.stable_parity ep
  exact ⟨δ, dp, eventually_atTop.mp stable⟩

end
end KiwiLean.R199
