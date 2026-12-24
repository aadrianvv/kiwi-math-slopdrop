module

public import KiwiLean.P5a.FineDensity
public import KiwiLean.P5a.BernsteinClock
public import KiwiLean.P5a.UpperReduction

/-!
# Conditional hit probabilities for predictable fine bins

Freeze the current position and fine target before integrating the independent
next increment. We allow the policy to skip hits, so targets only have to fit
inside the designated integer cell on outcomes that actually score.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
  {a : ℤ → ℝ}

/-- An adapted zero-one observation can score only on hitting its predictable
bin. This includes the case where the policy stops before the horizon. -/
theorem Envelope.conditional (he : Envelope (X 0) μ a) (h : ClockLaw X μ)
    (ha : ∀ j, 0 ≤ a j) {M t : ℕ} (hM : 0 < M)
    {z : Ω → ℤ} {y Z : Ω → ℝ} (hm : Measurable[walkPast h.meas t] z)
    (hy : Measurable[walkPast h.meas t] y) (hZ : Measurable[walkPast h.meas (t+1)] Z)
    (hz : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hh : ∀ ω, Z ω = 1 → (z ω : ℝ) ≤ y ω ∧ y ω + 1/(M:ℝ) ≤ z ω + 1 ∧
      y ω ≤ walk (sample X ω) (t+1) ∧ walk (sample X ω) (t+1) < y ω + 1/(M:ℝ)) :
    μ[Z | walkPast h.meas t] ≤ᵐ[μ] fun ω => a ⌊walk (sample X ω) t - (z ω : ℝ)⌋ / M := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let S := fun ω => walk (sample X ω) t
  let E := {q : Ω × ℝ | ((z q.1 : ℝ) ≤ y q.1 ∧ y q.1 + 1/(M:ℝ) ≤ z q.1 + 1) ∧
    y q.1 ≤ S q.1 + q.2 ∧ S q.1 + q.2 < y q.1 + 1/(M:ℝ)}
  let f := E.indicator (fun _ => (1 : ℝ))
  have hzm : Measurable[walkPast h.meas t] (fun ω => (z ω : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hm
  have hS : Measurable[walkPast h.meas t] S := measurable_position h.meas t
  have hf : Measurable[(walkPast h.meas t).prod inferInstance] f := by
    apply measurable_const.indicator
    exact ((measurableSet_le hzm hy).inter
      (measurableSet_le (hy.add_const _) (hzm.add_const _))).preimage measurable_fst
      |>.inter ((measurableSet_le (hy.comp measurable_fst)
        ((hS.comp measurable_fst).add measurable_snd)).inter
          (measurableSet_lt ((hS.comp measurable_fst).add measurable_snd)
            ((hy.add_const _).comp measurable_fst)))
  have hi : Integrable (fun ω => f (ω, X t ω)) μ := by
    have hid : @Measurable Ω Ω m (walkPast h.meas t) id :=
      fun _ hs => (walkPast h.meas).le _ _ hs
    refine Integrable.of_bound (hf.comp (hid.prodMk (h.meas t))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    by_cases hq : (ω, X t ω) ∈ E <;> simp [f,hq]
  have hiZ : Integrable Z μ := by
    refine Integrable.of_bound (hZ.mono ((walkPast h.meas).le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rcases hz ω with he' | he' <;> simp [he']
  have hle : Z ≤ᵐ[μ] (fun ω => f (ω, X t ω)) := by
    refine ae_of_all _ fun ω => ?_
    rcases hz ω with he' | he'
    · by_cases hq : (ω, X t ω) ∈ E <;> simp [he',f,hq]
    obtain ⟨hl,hu,hbin⟩ := hh ω he'
    have hs : walk (sample X ω) (t+1) = S ω + X t ω := Finset.sum_range_succ _ _
    rw [hs] at hbin
    have hq : (ω, X t ω) ∈ E := ⟨⟨hl,hu⟩,hbin⟩
    simp [he',f,hq]
  have hcond := condExp_fresh ((walkPast h.meas).le t) (h.meas t)
    (walkPast_indep h.meas h.indep t) hf hi
  filter_upwards [condExp_mono (m := walkPast h.meas t) hiZ hi hle, hcond] with ω hω hω'
  have hme : Measurable (fun u => f (ω,u)) := hf.comp measurable_prodMk_left
  have heq : (∫ x, f (ω,X t x) ∂μ) = ∫ x, f (ω,X 0 x) ∂μ :=
    ((h.law t 0).comp hme).integral_eq
  refine ((hω.trans_eq hω').trans_eq heq).trans ?_
  by_cases hv : (z ω : ℝ) ≤ y ω ∧ y ω + 1/(M:ℝ) ≤ z ω + 1
  · let B := {x | y ω ≤ S ω + X 0 x ∧ S ω + X 0 x < y ω + 1/(M:ℝ)}
    have hb : MeasurableSet B :=
      (measurableSet_le measurable_const ((h.meas 0).const_add _)).inter
        (measurableSet_lt ((h.meas 0).const_add _) measurable_const)
    have he' : (fun x => f (ω,X 0 x)) = B.indicator (1 : Ω → ℝ) := by
      funext x
      simp only [f, E, B, Set.indicator, Set.mem_ofPred_eq, hv, true_and, Pi.one_apply]
    rw [he', integral_indicator_one hb]
    exact he _ _ _ M hM hv.1 hv.2
  · have he' (x : Ω) : f (ω,X 0 x) = 0 :=
      Set.indicator_of_notMem (fun hq => hv hq.1) _
    simp only [he', integral_zero]
    exact div_nonneg (ha _) (by positivity)

end KiwiLean.P5a.FineBins
