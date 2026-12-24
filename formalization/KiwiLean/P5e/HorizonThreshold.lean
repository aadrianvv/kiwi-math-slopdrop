import KiwiLean.P5e.DurationTail
import KiwiLean.P5e.BonusTail

/-! Positive clipped mean at a triadic scale gives a high reward with
positive probability before the fixed cubic clock. The reward and clock
may be arbitrarily correlated. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℕ → ℕ} {ε C : ℝ} {τ : ℕ → Ω → ℝ}

def earlyReward (T : ℕ → Ω → ℝ) (F : Ω → ℕ → ℕ) (k A : ℕ) (H : ℝ) : Set Ω :=
  {ω | H/8 ≤ (F ω k:ℝ) ∧ T k ω ≤ (A:ℝ)*k^3}

theorem early_reward (hi : ∀ i, IdentDistrib (τ 0) (τ i) μ μ)
    (ht : ∀ i, Measurable (τ i))
    (hs : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < τ 0 ω} ≤ C / x^(1/3:ℝ))
    {T : ℕ → Ω → ℝ} (hd : ∀ k, ∀ᵐ ω ∂μ, T k ω = ∑ i ∈ range k, τ i ω)
    (hf : ∀ k, Measurable (fun ω ↦ F ω k))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ ω, min (F ω k:ℝ) H ∂μ) / H) :
    ∃ A : ℕ, 0 < A ∧ ∀ j : ℕ, let k : ℕ := 3^j
      1/16 ≤ μ.real (earlyReward T F k A ((k:ℝ)^(1+ε))) := by
  obtain ⟨A,hA,hT⟩ := duration_horizon hi ht hs (show (0:ℝ) < 1/16 by norm_num)
  refine ⟨A,hA,fun j ↦ ?_⟩
  let k : ℕ := 3^j
  let H := (k:ℝ)^(1+ε)
  have hk : 0 < k := by unfold k; positivity
  have hp : 0 < H := Real.rpow_pos_of_pos (by positivity) _
  have hb : 1/8 ≤ μ.real {ω | H/8 ≤ (F ω k:ℝ)} :=
    quarter_tail hp ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp (hf k))
      (ae_of_all _ (fun ω ↦ Nat.cast_nonneg _)) (hc j)
  let L := {ω | (A:ℝ)*k^3 < ∑ i ∈ range k, τ i ω}
  have hw : {ω | H/8 ≤ (F ω k:ℝ)} ≤ᵐ[μ] earlyReward T F k A H ∪ L := by
    filter_upwards [hd k] with ω hω
    intro hy
    rcases le_or_gt (T k ω) ((A:ℝ)*k^3) with h|h
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr (show (A:ℝ)*k^3 < ∑ i ∈ range k, τ i ω by rwa [← hω])
  have hu := hb.trans ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hw)).trans
    (measureReal_union_le _ _))
  have hl : μ.real L ≤ 1/16 := hT k hk
  change 1/16 ≤ μ.real (earlyReward T F k A H)
  linarith only [hu,hl]

#print axioms early_reward
end
end KiwiLean.P5e.Bonus
