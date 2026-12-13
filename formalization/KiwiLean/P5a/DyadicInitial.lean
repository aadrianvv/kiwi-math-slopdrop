module

public import KiwiLean.P5a.DyadicInitialVariance

/-! # Initial-resolution estimate for the actual rounded policy

This is the whole estimate (12) in per-parent units. The event cost is
for this level and density, in addition to the pre-existing joint clock
events. No union is taken over selected subsets or imbalance classes. -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset MeasureTheory ClockGrid SparseReplay
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n m i : ℕ} {B C c : ℝ}

noncomputable def SparseReplay.initialBound (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (c B C : ℝ) :=
  sparseSumConstant groupConstant
    (5 * initialConstant (1 + ∫ x, X 0 x ^ 2 ∂μ) c B) (packetConstant C)

theorem ClockLaw.initial_estimate (h : ClockLaw X μ) (hn : 2 ≤ n) (hn' : n ≤ (2^d)^2)
    (hM : clockMass μ X < log n) (hL : 1 ≤ log n)
    (hm : start (log n) ≤ m+1) (hd : m+1 < d)
    (hN : (log n)^12 ≤ (2:ℝ)^(m+1)) (hmd : (d:ℝ) ≤ 2*log n) (hi : i ≤ d)
    (hr : (log n)^(3/2:ℝ) ≤ (2:ℝ)^i) (hu : (2:ℝ)^i ≤ (log n)^4)
    (hl : 1 ≤ log (2*(2:ℝ)^i))
    (hbase : √((2:ℝ)^i) * log (2*(2:ℝ)^i)^4 ≤ ((2:ℝ)^i)^(2/3:ℝ))
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C) (hB : 0 ≤ B) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      let ρ := (2:ℝ)^i
      let K := clock μ (X 0)
      let W := walk (sample X ω)
      VarianceInputs μ (X 0) W n r d ρ B →
      ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
      ∀ z, IsSchedule r (2^d) z →
        let D := density K W z n r d
        let a := fun p => clockWeight ρ (rounded ρ (D (m+1) p))
        let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) (m+1)
        let T := comparisonTree μ (X 0) W z n r d (c*ρ^(2/3:ℝ)) (m+1)
        |𝔼 p, a p * T p| ≤ initialBound μ X c B C * ρ^(1/3:ℝ) * √A := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hρ : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  obtain ⟨E,hE,he⟩ := h.sparse_radius hn hn' hM (zero_lt_one.trans_le hL) hm hd hρ hr hc hC h₀ r
  refine ⟨E,hE,?_⟩
  intro ω hω ρ K W hvar hcharge hocc z hz D a A T
  have hD : ∀ l p, 0 ≤ D l p := density_nonneg hK
  have hmean (l) : (𝔼 p, D l p) ≤ ρ := (density_mean_le hK hz l).trans hocc
  let F := initialConstant (1 + ∫ x, X 0 x ^ 2 ∂μ) c B
  have hy : 0 ≤ ∫ x, X 0 x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hF : 0 ≤ F := initialConstant_nonneg (by positivity) (zero_le_one.trans hc) hB
  refine initial_sum (i := i) hD hmean h₀ hF hL hN ((Nat.cast_le.mpr hd.le).trans hmd)
    ((Nat.cast_le.mpr hi).trans hmd) hu (fun p => a p * T p) ?_
  intro j
  dsimp only
  intro hS
  have hv := initial_frozen h.square h.centered h.near hc hC hρ hl hbase hB hvar hm hd hz j
  let S := group D ρ (m+1) j
  have hs := he ω hω hcharge hocc z hz S hS _
    (initialVariance_nonneg D (zero_le_one.trans hρ) hF (m+1) j) hv
  have hw : (∑ p ∈ S, a p * T p) = ∑ p ∈ S, weights ρ D S p * T p := by
    exact sum_congr rfl fun p hp => by rw [weights,ite_eq_left hp]
  change |∑ p ∈ S, a p * T p| / (2:ℝ)^(m+1) ≤ _
  rw [hw]
  exact hs

end KiwiLean.P5a
