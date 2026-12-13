import KiwiLean.P5d.HighAsymptotic
import KiwiLean.P5d.SimpleExponent

/-! The vanishing-upper-exponent part of the multidimensional simple
walk question, with deterministic coefficients and no coupling input.
The upper sequence can itself have leading term 1/d. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
noncomputable section

private theorem below_power {s : ℕ → ℝ} {a b : ℝ}
    (ht : Tendsto (fun n : ℕ ↦ log (s n) / log n) atTop (𝓝 b)) (ha : b < a) :
    ∀ᶠ n : ℕ in atTop, s n < (n:ℝ)^a := by
  filter_upwards [ht.eventually_lt_const ha,eventually_gt_atTop 1] with n hn hn'
  have hp : (1:ℝ) < n := by exact_mod_cast hn'
  have hq := zero_lt_one.trans hp
  by_cases hs : 0 < s n
  · apply (Real.log_lt_log_iff hs (by positivity)).mp
    rw [Real.log_rpow hq]
    exact (div_lt_iff₀ (log_pos hp)).mp hn
  exact lt_of_le_of_lt (le_of_not_gt hs) (by positivity)

theorem simple_upper_exponents :
    ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ (d:ℝ)*C d) atTop (𝓝 1) ∧
      ∀ d : ℕ, 2 ≤ d → 0 < C d ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
          {Y : Ω → ℕ → Simple.Direction d}, Measurable Y →
          iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω) →
          (∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions d) (P : Measure Ω)) →
          (∀ᶠ n : ℕ in atTop, expectedWeak P (Simple.steps Y) n < (n:ℝ)^(C d)) ∧
          ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n : ℕ in atTop,
            (weakLis n (Simple.steps Y ω):ℝ) < (n:ℝ)^(C d) := by
  let C (d : ℕ) := exponent (identityMatrix d) + ((d:ℝ)⁻¹)^2
  have ht : Tendsto (fun d : ℕ ↦ (d:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨C,?_,?_,?_⟩
  · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using identity_vanish.add (ht.pow 2)
  · have hh := identity_limit.add ht
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    unfold C
    rw [mul_add,sq,← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  intro d hd
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he : exponent (identityMatrix d) < C d := lt_add_of_pos_right _ (by positivity)
  refine ⟨lt_of_le_of_lt (gamma_nonneg (wiener (identityMatrix d))) he,?_⟩
  intro Ω _ P Y hm hi hl
  obtain ⟨_,hw,ha⟩ := Simple.simple_exponent hd hm hi hl
  refine ⟨below_power hw he,?_⟩
  filter_upwards [ha] with ω hω
  exact below_power hω.2 he

#print axioms simple_upper_exponents
end
end KiwiLean.P5d.High
