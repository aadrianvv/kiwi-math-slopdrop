import KiwiLean.P5e.DirectSurplus
import KiwiLean.P5e.DirectScale
import KiwiLean.P5e.DirectCertificate

/-! Final transfer from identically distributed stopping-block durations
and clipped triadic rewards to strict walk certificates only. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Finset Filter
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ProbabilityMeasure (WalkPath 2)}
  {Ξ : Type} [MeasurableSpace Ξ] {P : ProbabilityMeasure Ξ} {X : Ξ → ℕ → VectorD 2}
  {F : Ω → ℕ → ℕ} {T τ : ℕ → Ω → ℝ} {Y : Ω → ℝ≥0 → VectorD 2}
  {C ε : ℝ}

theorem reward_certificates (hi : WalkIID X (P : Measure Ξ))
    (hB : BrownianMesh X (P : Measure Ξ) B) (hε : 0 < ε)
    (hlaw : ∀ i, IdentDistrib (τ 0) (τ i) μ μ)
    (ht : ∀ i, Measurable (τ i))
    (hs : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < τ 0 ω} ≤ C / x^(1/3:ℝ))
    (hd : ∀ k, ∀ᵐ ω ∂μ, T k ω = ∑ i ∈ range k, τ i ω)
    (hf : ∀ k, Measurable (fun ω ↦ F ω k))
    (ha : ∀ k, ∀ᵐ ω ∂μ, RewardWitness (Y ω) (T k ω) (F ω k))
    (hw : ∀ N : ℕ, 0 < N → ∃ W : Ω → WalkPath 2,
      HasLaw W (B : Measure (WalkPath 2)) μ ∧ ∀ᵐ ω ∂μ, Rescaled (Y ω) N (W ω))
    (hc' : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ ω, min (F ω k:ℝ) H ∂μ) / H) :
    ∀ c : ℝ, 0 ≤ c → c < (1+ε)/3 → Certified B 2 c := by
  intro c hc hcg
  obtain ⟨r,hcr,hr⟩ := exists_between hcg
  obtain ⟨A,hA,he⟩ := early_reward hlaw ht hs hd hf hc'
  refine direct_certificate hc hcr ?_
  filter_upwards [eventually_gt_atTop 1,direct_scale hA hε hr,
    rough_bound hi hB,direct_budget hB] with N hn hj hrough hbudget
  intro hdy
  obtain ⟨j,hN,hK⟩ := hj
  let k := (3:ℕ)^j
  let H := (k:ℝ)^(1+ε)
  have hpos : 0 < N := zero_lt_one.trans hn
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hH : 0 < H := by unfold H k; positivity
  obtain ⟨W,hW,hres⟩ := hw N hpos
  refine ⟨meshSteps N H,meshMargin N,by unfold meshSteps; exact Nat.ceil_pos.mpr (by positivity),
    by unfold meshMargin; positivity,hbudget.1,?_,hK⟩
  exact direct_surplus hn hN (he j) (ha _) hW hres (hrough hdy) hbudget.2

#print axioms reward_certificates
end
end KiwiLean.P5e.Bonus
