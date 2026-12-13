import KiwiLean.P5e.DirectMesh
import KiwiLean.P5e.HorizonThreshold

/-! A uniformly positive Gaussian mesh surplus obtained from anchored
rewards, without any comparison between strict and weak cell counts. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Filter Real
open scoped NNReal
noncomputable section

variable {B : ProbabilityMeasure (WalkPath 2)}
  {Ξ : Type} [MeasurableSpace Ξ] {P : ProbabilityMeasure Ξ} {X : Ξ → ℕ → VectorD 2}

theorem direct_budget (hB : BrownianMesh X (P : Measure Ξ) B) :
    ∀ᶠ N : ℕ in atTop, 2*(2:ℝ) ≤ (((N-1:ℕ):ℝ)+1)*(meshMargin N)^2 ∧
      (meshLaw (N-1) B : Measure (Fin (N-1+2) → VectorD 2)).real
        (endpointLarge (N-1) (meshMargin N)) ≤ 1/256 := by
  let V := traceVariance X (P : Measure Ξ)
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1024*exp (V/2)),
    eventually_gt_atTop 0] with N hN hV hn
  have hn' : 0 < (N:ℝ) := by positivity
  have hp : 0 < log N := by linarith
  have he : N-1+1 = N := by omega
  have he' : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast he
  have ha : 0 < meshMargin N := by unfold meshMargin; positivity
  constructor
  · rw [meshMargin,he',div_pow,Real.sq_sqrt hn'.le,mul_div_cancel₀ _ hn'.ne']
    nlinarith
  have h := hB.endpoint_tail (N-1) ha
  rw [he,he',show √(N:ℝ)*meshMargin N / 2 = 2 * log N by
      unfold meshMargin
      rw [mul_div_cancel₀ _ (by positivity : (√(N:ℝ)) ≠ 0)]
      ring,
    exp_sub,two_mul (log (N:ℝ)),exp_add,exp_log hn',← sq (N:ℝ)] at h
  refine h.trans ?_
  change (N:ℝ) * ((2:ℕ) * (2 * (exp (V/2) / ((N:ℝ)^2)))) ≤ 1/256
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [hV]

theorem direct_surplus {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℕ → ℕ} {T : ℕ → Ω → ℝ} {Y : Ω → ℝ≥0 → VectorD 2}
    {W : Ω → WalkPath 2} {k N A : ℕ} {H : ℝ} (hN : 1 < N) (ha : A*k^3 ≤ N)
    (he : 1/16 ≤ μ.real (earlyReward T F k A H))
    (hf : ∀ᵐ ω ∂μ, RewardWitness (Y ω) (T k ω) (F ω k))
    (hw : HasLaw W (B : Measure (WalkPath 2)) μ)
    (hs : ∀ᵐ ω ∂μ, Rescaled (Y ω) N (W ω))
    (hr : (B : Measure (WalkPath 2)).real (rough N) ≤ 1/32)
    (hd : (meshLaw (N-1) B : Measure (Fin (N-1+2) → VectorD 2)).real
      (endpointLarge (N-1) (meshMargin N)) ≤ 1/256) :
    3/128 ≤ gapSurplus B (N-1) (meshSteps N H) (meshMargin N) := by
  let E := meshSample (N-1) ⁻¹' meshGap (d := 2) (N-1) (meshSteps N H) (14*meshMargin N)
  have hm : MeasurableSet E := (meshGap_open _ _ _).measurableSet.preimage
    (meshSample_continuous _).measurable
  have hh : earlyReward T F k A H ≤ᵐ[μ] W ⁻¹' (E ∪ rough N) := by
    filter_upwards [hf,hs] with ω ho hω
    rintro ⟨hl,ht⟩
    by_cases h : W ω ∈ rough N
    · exact Or.inr h
    · have hT : T k ω ≤ N := ht.trans (by exact_mod_cast ha)
      exact Or.inl (ho.mesh hN hT hω h hl)
  have hu := he.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hh))
  have hmap : μ.real (W ⁻¹' (E ∪ rough N)) = (B : Measure (WalkPath 2)).real (E ∪ rough N) :=
    hw.measureReal_eq (p := fun w ↦ w ∈ E ∪ rough N) (hm.union (rough_meas N))
  change 1/16 ≤ μ.real (W ⁻¹' (E ∪ rough N)) at hu
  rw [hmap] at hu
  rw [gapSurplus,meshLaw_real _ _ (meshGap_open _ _ _).measurableSet]
  have hE : 1/32 ≤ (B : Measure (WalkPath 2)).real E := by
    linarith only [hu.trans (measureReal_union_le E (rough N)),hr]
  unfold E at hE
  linarith only [hE,hd]

#print axioms direct_surplus
end
end KiwiLean.P5e.Bonus
