import KiwiLean.R404.Dec26OrdinaryPaddedListLimits

/-! Compact extraction for a countable table, not a separate compact
extraction for each experiment. Each room sees the *same* microscopic
Bernoulli configuration; the one subsequence preserves correlations. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryListLimit
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal Topology

variable {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

theorem compact_panels (P:ℕ→ProbabilityMeasure (ℕ→ℕ→Y)) {B:ℕ→Set Y} (hc:∀j,IsCompact (B j))
    (supported : ∀ n, (P n:Measure (ℕ→ℕ→Y)) {z|∀i j,z i j∈B i}ᶜ=0) :
    ∃ (Q:ProbabilityMeasure (ℕ→ℕ→Y)) (k:ℕ→ℕ), StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 Q) := by
  let S : Set (ℕ→ℕ→Y) := {z|∀i j,z i j∈B i}
  have compact : IsCompact S := by
    have eq : S=Set.pi univ (fun i=>Set.pi univ (fun _ : ℕ=>B i)) := by ext z;simp [S,Set.mem_pi]
    rw [eq]
    exact isCompact_univ_pi (fun i=>isCompact_univ_pi (fun _=>hc i))
  let A : Set (ProbabilityMeasure (ℕ→ℕ→Y)) := {q|∀ _j:ℕ,q Sᶜ ≤ 0}
  have ca : IsCompact A :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u:=fun _=>0)
      tendsto_const_nhds (K:=fun _=>S) (fun _=>compact) (Or.inr monotone_const)
  have incl (n) : P n∈A := by
    intro j
    have hs : (P n:Measure (ℕ→ℕ→Y)) Sᶜ=0 := supported n
    change ((P n:Measure (ℕ→ℕ→Y)) Sᶜ).toNNReal ≤ 0
    rw [hs,ENNReal.toNNReal_zero]
  obtain ⟨q,_,k,hk,h⟩:=ca.tendsto_subseq incl
  exact ⟨q,k,hk,h⟩

theorem finite_panels_at_limit (pad:Y) (H:ℕ→ℕ) (Q:ProbabilityMeasure (ℕ→ℕ→Y))
    (P:ℕ→ProbabilityMeasure (ℕ→ℕ→Y)) (lim:Tendsto P atTop (𝓝 Q))
    (cap:∀i k:ℕ,∀ᶠ n in atTop,(P n:Measure (ℕ→ℕ→Y)) ((fun z=>z i) ⁻¹' late pad (H i*k))
        ≤ ENNReal.ofReal ((H i:ℝ)*(1/2:ℝ)^k)) :
    (∀ i k:ℕ,(Q:Measure (ℕ→ℕ→Y)) ((fun z=>z i) ⁻¹' late pad (H i*k)) ≤ ENNReal.ofReal ((H i:ℝ)*(1/2:ℝ)^k)) ∧
    ∀ᵐ z ∂(Q:Measure (ℕ→ℕ→Y)), ∀i,∀ᶠ j in atTop,z i j=pad := by
  have bound (i k:ℕ) := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim
      ((late_open pad (H i*k)).preimage (continuous_apply i))).trans
      (liminf_le_of_frequently_le' (cap i k).frequently)
  refine ⟨bound,ae_all_iff.mpr (fun i=> ?_)⟩
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  have lim0 : Tendsto (fun k:ℕ=>ENNReal.ofReal ((H i:ℝ)*(1/2:ℝ)^k)) atTop (𝓝 0) := by
    have base := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    simpa only [mul_zero, ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (base.const_mul (H i:ℝ))
  apply ge_of_tendsto' lim0
  intro k
  apply (measure_mono ?_).trans (bound i k)
  intro z hz
  change ¬(∀ᶠ j in atTop,z i j=pad) at hz
  by_contra miss
  apply hz
  filter_upwards [eventually_ge_atTop (H i*k)] with j hj
  by_contra h
  exact miss ⟨j,hj,h⟩

#print axioms compact_panels
#print axioms finite_panels_at_limit
end KiwiLean.R404.OrdinaryListLimit
end
