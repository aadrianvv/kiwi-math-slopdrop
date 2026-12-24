import KiwiLean.P5e.HorizonThreshold
import KiwiLean.P5e.HorizonWitness
import KiwiLean.P5d.ExponentUpper

/-! The finite-horizon transfer from an anchored reward to the P5d
closed-cell functional. No independence of the reward and modulus events
is required, nor a measurable choice of maximizing chains. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Filter Real
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ProbabilityMeasure (WalkPath 2)}
  {F : Ω → ℕ → ℕ} {T : ℕ → Ω → ℝ} {Y : Ω → ℝ≥0 → VectorD 2}
  {W : Ω → WalkPath 2} {k N A : ℕ} {H : ℝ}

theorem finite_mean (hN : 0 < N) (ha : A*k^3 ≤ N) (hp : 0 ≤ H)
    (he : 1/16 ≤ μ.real (earlyReward T F k A H))
    (hf : ∀ᵐ ω ∂μ, RewardWitness (Y ω) (T k ω) (F ω k))
    (hw : HasLaw W (B : Measure (WalkPath 2)) μ)
    (hs : ∀ᵐ ω ∂μ, Rescaled (Y ω) N (W ω))
    (hr : (B : Measure (WalkPath 2)).real (rough N) ≤ 1/32) :
    H ≤ 256 * (24*log N+1) * cellMean N B := by
  let ν := (B : Measure (WalkPath 2))
  let b := 24*log N+1
  let E := {w : WalkPath 2 | H/8 ≤ b * (P5d.count N w:ℝ)}
  have hm : MeasurableSet E := measurableSet_le measurable_const
    (measurable_const.mul ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
      (count_measurable N)))
  have hh : earlyReward T F k A H ≤ᵐ[μ] W ⁻¹' (E ∪ rough N) := by
    filter_upwards [hf,hs] with ω ho hω
    rintro ⟨hl,ht⟩
    by_cases h : W ω ∈ rough N
    · exact Or.inr h
    · have hT : T k ω ≤ N := ht.trans (by exact_mod_cast ha)
      exact Or.inl (hl.trans (ho.count_le hN hT hω h))
  have hu := he.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hh))
  have hmap : μ.real (W ⁻¹' (E ∪ rough N)) = ν.real (E ∪ rough N) :=
    hw.measureReal_eq (p := fun w ↦ w ∈ E ∪ rough N) (hm.union (rough_meas N))
  change 1/16 ≤ μ.real (W ⁻¹' (E ∪ rough N)) at hu
  rw [hmap] at hu
  have hb : 0 ≤ b := by
    have := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N from hN))
    unfold b
    positivity
  have hp' : 1/32 ≤ ν.real E := by
    have hn : ν.real (rough N) ≤ 1/32 := hr
    linarith only [hu.trans (measureReal_union_le E (rough N)),hn]
  have hi : Integrable (fun w : WalkPath 2 ↦ (P5d.count N w:ℝ)) ν :=
    count_integrable _ (count_le N) (fun j ↦ (count_closed N j).measurableSet)
  have hc := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun w ↦ mul_nonneg hb (Nat.cast_nonneg (P5d.count N w)))
    (hi.const_mul b) (H/8)
  rw [integral_const_mul] at hc
  change H/8 * ν.real E ≤ b * cellMean N B at hc
  change H ≤ 256 * b * cellMean N B
  linarith only [hc,mul_le_mul_of_nonneg_left hp' (show 0 ≤ H/8 by positivity)]

#print axioms finite_mean
end
end KiwiLean.P5e.Bonus
