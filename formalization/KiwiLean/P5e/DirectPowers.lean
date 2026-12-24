import KiwiLean.P5e.PlanarWalkTransfer

/-! Lower powers from strict certificates below a stated threshold.
No Gaussian gap completeness assertion occurs in this implication. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Filter Real Matrix
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X : Ω → ℕ → VectorD 2} {c r : ℝ} {B : ProbabilityMeasure (WalkPath 2)}

def WalkLowerPowers (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD 2) (r : ℝ) : Prop :=
  (∀ a : ℝ, a < r → ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^a < expectedStrict P X n ∧ (n:ℝ)^a < expectedWeak P X n) ∧
  ∀ᵐ ω ∂(P : Measure Ω), ∀ a : ℝ, a < r → ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^a < strictLis n (X ω) ∧ (n:ℝ)^a < weakLis n (X ω)

private theorem lower_power {s : ℕ → ℝ} (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    (hm : Monotone s) (hr : RateLower (fun m ↦ s (2^m)) r)
    {a : ℝ} (ha : a < r) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^a < s n := by
  filter_upwards [all_horizons_lower hs hm hr a ha,eventually_gt_atTop 1] with n hn hn'
  have hp : (1:ℝ) < n := by exact_mod_cast hn'
  have hq := zero_lt_one.trans hp
  apply (Real.log_lt_log_iff (by positivity) (zero_lt_one.trans_le (hs n (by omega)))).mp
  rw [Real.log_rpow hq]
  exact (lt_div_iff₀ (log_pos hp)).mp hn

theorem powers_of_certificates (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : ∀ a : ℝ, 0 ≤ a → a < r → Certified B (traceVariance X (P : Measure Ω)) a) :
    WalkLowerPowers P X r := by
  have hr : RateLower (fun m ↦ expectedStrict P X (2^m)) r := by
    intro a ha
    by_cases hn : a < 0
    · exact Eventually.of_forall (fun n ↦ hn.trans_le
        (div_nonneg (logb_nonneg (by norm_num : (1:ℝ) < 2)
          (h.strict_mean_pos _ (by positivity : 0 < (2:ℕ)^n))) (Nat.cast_nonneg _)))
    exact h.certified_rate hB (hg a (le_of_not_gt hn) ha)
  constructor
  · intro a ha
    filter_upwards [lower_power h.strict_mean_pos h.strict_mean_mono hr ha] with n hn
    refine ⟨hn,hn.trans_le ?_⟩
    exact integral_mono (h.strict_integrable n) (h.weak_integrable n)
      (fun ω ↦ Nat.cast_le.mpr (strict_le_weak _ _))
  filter_upwards [h.ae_strict] with ω hω
  have hp (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ strictLis n (X ω) := by
    exact_mod_cast (show 1 ≤ strictLis n (X ω) from strict_nonempty hn _)
  have he : RateLower (fun m ↦ (strictLis (2^m) (X ω):ℝ)) r := by
    apply hr.polynomial (fun _ ↦ h.strict_mean_pos _ (by positivity))
      (fun _ ↦ hp _ (by positivity))
    filter_upwards [hω,eventually_gt_atTop 0] with m hm hmp
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hmp
    have hc : (⌈6 * log (m:ℝ)⌉₊:ℝ) < 6*log (m:ℝ)+1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (log_nonneg h₁))
    exact hm.1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hc,h₁,log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)] :
        8*(⌈6 * log (m:ℝ)⌉₊:ℝ) ≤ 56*(m:ℝ)) (Nat.cast_nonneg _))
  have hm : Monotone (fun n ↦ (strictLis n (X ω):ℝ)) :=
    fun _ _ hij ↦ Nat.cast_le.mpr ((strict_wordScore 2).mono hij (X ω))
  intro a ha
  filter_upwards [lower_power hp hm he ha] with n hn
  exact ⟨hn,hn.trans_le (Nat.cast_le.mpr (strict_le_weak n (X ω)))⟩

theorem isotropic_lower_of_certificates (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov)
    (hg : ∀ a : ℝ, 0 ≤ a → a < r → Certified (wiener unitCov) 2 a) :
    WalkLowerPowers P X r := by
  let u : VectorD 2 := fun _ ↦ √(c⁻¹)
  have hu : ∀ i, 0 < u i := fun _ ↦ Real.sqrt_pos.mpr (inv_pos.mpr hc)
  let Y := fun ω ↦ reweight u ∘ X ω
  have hy : WalkIID Y (P : Measure Ω) := h.reweighted u
  have hv : stepCovariance Y (P : Measure Ω) = unitCov := by
    unfold Y u
    rw [reweight_covariance,he,diagonal_sqrt_mul _ (inv_pos.mpr hc),inv_smul_smul₀ hc.ne']
  have hh : WalkLowerPowers P Y r :=
    powers_of_certificates hy (hy.wiener_mesh PosSemidef.one hv) (by rwa [unit_trace hy hv])
  simpa only [WalkLowerPowers,Y,expectedStrict,expectedWeak,countMean,
    reweight_strict hu,reweight_weak hu] using hh

#print axioms powers_of_certificates
#print axioms isotropic_lower_of_certificates
end
end KiwiLean.P5e
