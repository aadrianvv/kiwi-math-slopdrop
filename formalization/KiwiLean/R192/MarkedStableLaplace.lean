import KiwiLean.R192.PositiveStableLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
# R192 §1: marked stable sums

Fubini integrates out the actual jump size on the Gamma-normalized
intensity. A zero-test limit shows the resulting series is finite
almost surely, so the final expectation uses the actual real sum.
No independence of colors after forgetting the labels is assumed.
-/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

namespace KiwiLean.R192.MarkedStableLaplace

open PositiveStableLaw SigmaFinitePoissonLaplace CountableLaplaceAssembly

variable {A : Type*} [MeasurableSpace A]

/-- Real nonnegative mark weighted by the jump size. -/
def observable (b : A → ℝ) (z : ℝ × A) : ℝ := b z.2 * mark z.1

theorem measurable_observable {b : A → ℝ} (hb : Measurable b) :
    Measurable (observable b) :=
  (hb.comp measurable_snd).mul (measurable_mark.comp measurable_fst)

omit [MeasurableSpace A] in
theorem observable_nonneg {b : A → ℝ} (hb : ∀ u, 0 ≤ b u) (z : ℝ × A) :
    0 ≤ observable b z :=
  mul_nonneg (hb z.2) (mark_nonneg z.1)

/-- The exact deterministic Fubini step for the directional marks. No
uniform bound is needed if the directional exponent is integrable. -/
theorem jump_decrement_integral (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ} {b : A → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (bm : Measurable b) (bn : ∀ u, 0 ≤ b u)
    (hpower : Integrable (fun u => b u ^ α) ν) :
    Integrable (fun z => 1 - Real.exp (-(observable b z))) ((jumpMeasure α).prod ν) ∧
      (∫ z, 1 - Real.exp (-(observable b z)) ∂(jumpMeasure α).prod ν) =
        ∫ u, b u ^ α ∂ν := by
  let f : ℝ × A → ℝ := fun z => 1 - Real.exp (-(observable b z))
  have fm : Measurable f :=
    measurable_const.sub (Real.measurable_exp.comp (measurable_observable bm).neg)
  have fn (z : ℝ × A) : 0 ≤ f z :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (observable_nonneg bn z)))
  have inner (u : A) : (∫ t, f (t, u) ∂jumpMeasure α) = b u ^ α :=
    integral_decrement hα hα₁ (bn u)
  have innerNorm (u : A) : (∫ t, ‖f (t, u)‖ ∂jumpMeasure α) = b u ^ α := by
    calc
      _ = ∫ t, f (t, u) ∂jumpMeasure α :=
        integral_congr_ae (ae_of_all _ fun t => Real.norm_of_nonneg (fn (t, u)))
      _ = _ := inner u
  have innerInt (u : A) : Integrable (fun t : ℝ => f (t, u)) (jumpMeasure α) :=
    integrable_decrement (b := b u) hα hα₁ (bn u)
  have fi : Integrable f ((jumpMeasure α).prod ν) := by
    have families : ∀ᵐ u ∂ν, Integrable (fun t : ℝ => f (t, u)) (jumpMeasure α) :=
      ae_of_all ν innerInt
    have normSum : Integrable (fun u => ∫ t, ‖f (t, u)‖ ∂jumpMeasure α) ν := by
      simpa only [innerNorm] using hpower
    exact (integrable_prod_iff' (μ := jumpMeasure α) (ν := ν) (f := f)
      fm.aestronglyMeasurable).mpr ⟨families, normSum⟩
  refine ⟨fi, ?_⟩
  rw [integral_prod_symm f fi]
  exact integral_congr_ae (ae_of_all _ inner)

variable [Nonempty A]

/-- The honest joint law of Gamma jumps with finite directional intensity. -/
noncomputable def markedCloud (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) :
    Measure (Cloud (ℝ × A)) :=
  cloudLaw ((jumpMeasure α).prod ν)

instance (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) :
    IsProbabilityMeasure (markedCloud ν α) := by unfold markedCloud; infer_instance

theorem scaled_jump_laplace (ν : Measure A) [IsFiniteMeasure ν] {α c : ℝ} {b : A → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (bm : Measurable b) (bn : ∀ u, 0 ≤ b u)
    (hpower : Integrable (fun u => b u ^ α) ν) (hc : 0 ≤ c) :
    (∫ η, expNegSum (fun n => c * stratumSum (observable b) n η) ∂markedCloud ν α) =
      Real.exp (-(c ^ α * ∫ u, b u ^ α ∂ν)) := by
  have scaledPower : Integrable (fun u => (c * b u) ^ α) ν := by
    simpa only [Real.mul_rpow hc (bn _)] using hpower.const_mul (c ^ α)
  obtain ⟨int, eq⟩ := jump_decrement_integral ν hα hα₁ (bm.const_mul c)
    (fun u => mul_nonneg hc (bn u)) scaledPower
  have scale (n : ℕ) (η : Cloud (ℝ × A)) :
      stratumSum (observable (fun u => c * b u)) n η = c * stratumSum (observable b) n η := by
    simp only [stratumSum, FiniteMarkedPoisson.markedSum, observable, mul_assoc, Finset.mul_sum]
  have weight := laplace_cloud ((jumpMeasure α).prod ν) (measurable_observable (bm.const_mul c))
    (observable_nonneg (fun u => mul_nonneg hc (bn u))) int
  simpa only [markedCloud, scale, eq, Real.mul_rpow hc (bn _), integral_const_mul] using weight

/-- A Laplace transform tending to one at positive tests approaching
zero forces the nonnegative series to be finite almost surely. -/
theorem summable_ae_of_scaled_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α K : ℝ}
    (hα : 0 < α) (xm : ∀ n, Measurable (X n)) (xn : ∀ n ω, 0 ≤ X n ω)
    (laplace : ∀ c : ℝ, 0 < c →
      (∫ ω, expNegSum (fun n => c * X n ω) ∂μ) = Real.exp (-(c ^ α * K))) :
    ∀ᵐ ω ∂μ, Summable (fun n => X n ω) := by
  classical
  let good : Set Ω := {ω | Summable (fun n => X n ω)}
  have goodMeas : MeasurableSet good := by
    have eq : good = {ω | 0 < expNegSum (fun n => X n ω)} := by
      ext ω
      change Summable (fun n => X n ω) ↔ 0 < expNegSum (fun n => X n ω)
      by_cases h : Summable (fun n => X n ω) <;> simp [expNegSum, h, Real.exp_pos]
    rw [eq]
    exact measurableSet_lt measurable_const (measurable_expNegSum xm xn)
  have lower (c : ℝ) (hc : 0 < c) : Real.exp (-(c ^ α * K)) ≤ μ.real good := by
    rw [← laplace c hc, ← integral_indicator_one (μ := μ) goodMeas]
    have ha := measurable_expNegSum (fun n => (xm n).const_mul c)
      (fun n ω => mul_nonneg hc.le (xn n ω))
    have weight01 (ω : Ω) := expNegSum_mem_Icc (fun n => c * X n ω)
      (fun n => mul_nonneg hc.le (xn n ω))
    refine integral_mono_ae ((integrable_const (1 : ℝ)).mono' ha.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (weight01 ω).1]; exact (weight01 ω).2))
      ((integrable_const (1 : ℝ)).indicator goodMeas) (ae_of_all _ fun ω => ?_)
    change expNegSum (fun n => c * X n ω) ≤ good.indicator (fun _ => (1 : ℝ)) ω
    by_cases h : ω ∈ good
    · simpa only [Set.indicator_of_mem h, Pi.one_apply] using (weight01 ω).2
    · have div : ¬ Summable (fun n => c * X n ω) :=
        fun hs => h ((summable_mul_left_iff hc.ne').mp hs)
      rw [Set.indicator_of_notMem h, expNegSum, ite_eq_right div]
  let c (n : ℕ) : ℝ := 1 / (↑(n + 1) : ℝ)
  have cp (n : ℕ) : 0 < c n := by unfold c; positivity
  have c0 : Tendsto c atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto (fun n => Real.exp (-((c n) ^ α * K))) atTop (𝓝 1) := by
    have p := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp c0
    simpa only [Real.zero_rpow hα.ne', zero_mul, neg_zero, Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (p.mul_const K).neg
  have mass : μ.real good = 1 :=
    le_antisymm (measureReal_le_one) (le_of_tendsto' lim (fun n => lower _ (cp n)))
  exact (mem_ae_iff_prob_eq_one goodMeas).mpr ((ENNReal.toReal_eq_one_iff _).mp mass)

theorem summable_marked_ae (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ} {b : A → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (bm : Measurable b) (bn : ∀ u, 0 ≤ b u)
    (hpower : Integrable (fun u => b u ^ α) ν) :
    ∀ᵐ η ∂markedCloud ν α, Summable (fun n => stratumSum (observable b) n η) :=
  summable_ae_of_scaled_laplace hα (measurable_stratumSum (measurable_observable bm))
    (stratumSum_nonneg (observable_nonneg bn))
    (fun _ hc => scaled_jump_laplace ν hα hα₁ bm bn hpower hc.le)

/-- Laplace transform of the real sum of the weighted jumps.
Specialize `b u` to the squared scalar projection for R192 (1). -/
theorem marked_sum_laplace (ν : Measure A) [IsFiniteMeasure ν] {α c : ℝ} {b : A → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (bm : Measurable b) (bn : ∀ u, 0 ≤ b u)
    (hpower : Integrable (fun u => b u ^ α) ν) (hc : 0 ≤ c) :
    (∫ η, Real.exp (-(c * (∑' n, stratumSum (observable b) n η)))
      ∂markedCloud ν α) = Real.exp (-(c ^ α * ∫ u, b u ^ α ∂ν)) := by
  rw [← scaled_jump_laplace ν hα hα₁ bm bn hpower hc]
  apply integral_congr_ae
  filter_upwards [summable_marked_ae ν hα hα₁ bm bn hpower] with η hs
  classical
  rw [expNegSum, ite_eq_left (hs.mul_left c), tsum_mul_left]

end KiwiLean.R192.MarkedStableLaplace
