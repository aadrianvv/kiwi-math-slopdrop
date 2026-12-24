import KiwiLean.P5b.Strict
import KiwiLean.P5a.SpreadOrder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The density case of the sharp walk theorem contradicts the positive
√n log n coefficient in the continuous-step prediction. No interval
envelope condition on the density is needed. -/
namespace KiwiLean.P5b
open KiwiLean.P5a MeasureTheory Filter Real Topology
noncomputable section

theorem negligible {L : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < L n)
    (hl : Tendsto (fun n : ℕ ↦ log (L n / √n) / log (log n)) atTop (𝓝 (3/4:ℝ))) :
    Tendsto (fun n : ℕ ↦ L n / (√n * log n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ ↦ log (log n)) atTop atTop := tendsto_log_atTop.comp ht
  have hb := (hl.sub_const 1).neg_mul_atTop (by norm_num) hh
  refine (tendsto_exp_atBot.comp hb).congr' ?_
  filter_upwards [hp,ht.eventually_gt_atTop 0,hh.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n hm h₁ h₂ hn
  change exp ((log (L n / √n) / log (log n) - 1) * log (log n)) = _
  rw [sub_mul,div_mul_cancel₀ _ h₂.ne',one_mul,exp_sub,exp_log (by positivity),exp_log h₁,
    div_mul_eq_div_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

def ratio (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (strictLis n (sample X ω) : ℝ) / (√n * log n)

/-- At the original S₀,…,Sₙ₋₁ horizon, including the almost sure
comparison at all n simultaneously and the sharp mean order. -/
structure Comparison (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  ties : ∀ᵐ ω ∂μ, Function.Injective (walk (sample X ω))
  strict : ∀ᵐ ω ∂μ, ∀ n : ℕ, strictLis n (sample X ω) = lis n (sample X ω)
  rates : PowerRates X μ (3/4)
  order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c * √n * (log n)^(3/4:ℝ) ≤ strictMean X μ n ∧
    strictMean X μ n ≤ C * √n * (log n)^(3/4:ℝ)
  mean : Tendsto (fun n : ℕ ↦ strictMean X μ n / (√n * log n)) atTop (𝓝 0)
  almost : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ratio X n ω) atTop (𝓝 0)
  probability : TendstoInMeasure μ (ratio X) atTop (fun _ ↦ 0)

theorem density_comparison (h : CenteredWalk X μ) (ha : μ.map (X 0) ≪ volume) :
    Comparison X μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have he := ae_strict_eq h.toIID ha
  have hm := strictMean_eq h.toIID ha
  have hr := Renewal.density_rates h ha
  have hp : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ratio X n ω) atTop (𝓝 0) := by
    filter_upwards [he,hr.2.2] with ω hω hL
    unfold ratio
    simp only [hω]
    refine negligible ?_ hL
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact zero_lt_one.trans_le (Nat.one_le_cast.mpr (one_le_lis hn _))
  refine ⟨no_ties h.toIID ha,he,hr,?_,?_,hp,tendstoInMeasure_of_tendsto_ae ?_ hp⟩
  · obtain ⟨c,C,hc,hC,hb⟩ := hr.1
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [hb] with n hn
    rw [hm]
    exact ⟨hn.1,hn.2.1⟩
  · simp only [hm]
    refine negligible ?_ hr.2.1
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact zero_lt_one.trans_le (h.toIID.one_le_mean hn)
  · intro n
    refine ((h.toIID.integrable_lis n).div_const (√n*log n)).aestronglyMeasurable.congr ?_
    filter_upwards [he] with ω hω
    simp only [ratio,hω]

#print axioms density_comparison
end
end KiwiLean.P5b
