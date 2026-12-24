module

public import KiwiLean.P5a.SpreadStream

/-! # Conditional hit probabilities for a marked block trial -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

def Envelope (X : ℕ → Ω → ℝ) (μ : Measure Ω) (K : ℕ) (A : Set (ℕ → ℝ))
    (M : ℕ) (a : ℤ → ℝ) : Prop :=
  ∀ (s : ℝ) (z : ℤ) (y : ℝ), (z:ℝ) ≤ y → y + 1/(M:ℝ) ≤ z + 1 →
    μ.real {ω | sample X ω ∈ A ∧ y ≤ s + walk (sample X ω) K ∧
      s + walk (sample X ω) K < y + 1/(M:ℝ)} ≤ a ⌊s - (z:ℝ)⌋ / M

/-- An adapted zero-one observation can score only on hitting its predictable
bin. This includes the case where the policy stops before the horizon. -/
theorem Envelope.conditional (he : Envelope X μ K A M a) (hA : Mark K A)
    (h : ClockLaw X μ)
    (ha : ∀ j, 0 ≤ a j) {t : ℕ} (hM : 0 < M)
    {z : Ω → ℤ} {y Z : Ω → ℝ} (hm : Measurable[walkPast h.meas t] z)
    (hy : Measurable[walkPast h.meas t] y) (hZ : Measurable[walkPast h.meas (t+K)] Z)
    (hz : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hh : ∀ ω, Z ω = 1 → shift t (sample X ω) ∈ A ∧
      (z ω : ℝ) ≤ y ω ∧ y ω + 1/(M:ℝ) ≤ z ω + 1 ∧
      y ω ≤ walk (sample X ω) (t+K) ∧ walk (sample X ω) (t+K) < y ω + 1/(M:ℝ)) :
    μ[Z | walkPast h.meas t] ≤ᵐ[μ] fun ω => a ⌊walk (sample X ω) t - (z ω : ℝ)⌋ / M := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let S := fun ω => walk (sample X ω) t
  let E := {q : Ω × (ℕ → ℝ) | q.2 ∈ A ∧ ((z q.1 : ℝ) ≤ y q.1 ∧ y q.1 + 1/(M:ℝ) ≤ z q.1 + 1) ∧
    y q.1 ≤ S q.1 + walk q.2 K ∧ S q.1 + walk q.2 K < y q.1 + 1/(M:ℝ)}
  let f := E.indicator (fun _ => (1 : ℝ))
  have hzm : Measurable[walkPast h.meas t] (fun ω => (z ω : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hm
  have hS : Measurable[walkPast h.meas t] S := measurable_position h.meas t
  have hf : Measurable[(walkPast h.meas t).prod inferInstance] f := by
    apply measurable_const.indicator
    refine (hA.meas.preimage measurable_snd).inter ?_
    exact ((measurableSet_le hzm hy).inter
      (measurableSet_le (hy.add_const _) (hzm.add_const _))).preimage measurable_fst
      |>.inter ((measurableSet_le (hy.comp measurable_fst)
        ((hS.comp measurable_fst).add ((measurable_walk K).comp measurable_snd))).inter
          (measurableSet_lt ((hS.comp measurable_fst).add ((measurable_walk K).comp measurable_snd))
            ((hy.add_const _).comp measurable_fst)))
  let Y := shift t ∘ sample X
  have hY : Measurable Y := (measurable_shift t).comp h.toIID.sample_meas
  have hi : Integrable (fun ω => f (ω, Y ω)) μ := by
    have hid : @Measurable Ω Ω m (walkPast h.meas t) id :=
      fun _ hs => (walkPast h.meas).le _ _ hs
    refine Integrable.of_bound (hf.comp (hid.prodMk hY)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    by_cases hq : (ω, Y ω) ∈ E <;> simp [f,hq]
  have hiZ : Integrable Z μ := by
    refine Integrable.of_bound (hZ.mono ((walkPast h.meas).le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rcases hz ω with he' | he' <;> simp [he']
  have hle : Z ≤ᵐ[μ] (fun ω => f (ω, Y ω)) := by
    refine ae_of_all _ fun ω => ?_
    rcases hz ω with he' | he'
    · by_cases hq : (ω, Y ω) ∈ E <;> simp [he',f,hq]
    obtain ⟨ha',hl,hu,hbin⟩ := hh ω he'
    have hs : walk (sample X ω) (t+K) = S ω + walk (Y ω) K := walk_add _ _ _
    rw [hs] at hbin
    have hq : (ω, Y ω) ∈ E := ⟨ha',⟨hl,hu⟩,hbin⟩
    simp [he',f,hq]
  have hcond := condExp_stream ((walkPast h.meas).le t) hY
    (stream_indep h.toIID t) hf hi
  filter_upwards [condExp_mono (m := walkPast h.meas t) hiZ hi hle, hcond] with ω hω hω'
  have hme : Measurable (fun u => f (ω,u)) := hf.comp measurable_prodMk_left
  have heq : (∫ x, f (ω,Y x) ∂μ) = ∫ x, f (ω,sample X x) ∂μ :=
    ((h.toIID.shift_law t).comp hme).integral_eq
  refine ((hω.trans_eq hω').trans_eq heq).trans ?_
  by_cases hv : (z ω : ℝ) ≤ y ω ∧ y ω + 1/(M:ℝ) ≤ z ω + 1
  · let B := {x | sample X x ∈ A ∧ y ω ≤ S ω + walk (sample X x) K ∧ S ω + walk (sample X x) K < y ω + 1/(M:ℝ)}
    have hW := ((measurable_walk K).comp h.toIID.sample_meas).const_add (S ω)
    have hb : MeasurableSet B := (hA.meas.preimage h.toIID.sample_meas).inter
      ((measurableSet_le measurable_const hW).inter (measurableSet_lt hW measurable_const))
    have he' : (fun x => f (ω,sample X x)) = B.indicator (1 : Ω → ℝ) := by
      funext x
      have hb' : (ω,sample X x) ∈ E ↔ x ∈ B :=
        ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hv,h.2⟩⟩
      unfold f
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem (hb'.mpr hx),Set.indicator_of_mem hx,Pi.one_apply]
      · rw [Set.indicator_of_notMem (mt hb'.mp hx),Set.indicator_of_notMem hx]
    rw [he', integral_indicator_one hb]
    exact he _ _ _ hv.1 hv.2
  · have he' (x : Ω) : f (ω,sample X x) = 0 :=
      Set.indicator_of_notMem (fun hq => hv hq.2.1) _
    simp only [he', integral_zero]
    exact div_nonneg (ha _) (by positivity)
end KiwiLean.P5a.Spread
