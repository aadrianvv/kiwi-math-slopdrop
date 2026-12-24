import KiwiLean.R404.ShortcutClosedStateTails

/-! R404: weak evaluation at a varying clock. The first result is the
extended continuous mapping argument for measurable maps whose moving
evaluation is sequentially continuous outside a null set. The second
is the deterministic J1 time-change estimate. This file asserts no
GPS trajectory convergence. -/

noncomputable section

open Set Filter MeasureTheory Metric Function
open scoped ENNReal NNReal Topology

namespace KiwiLean.R404

theorem tendsto_probabilityMeasure_of_varying_map
    {X S : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hWeak : Tendsto μn atTop (𝓝 μ))
    (Fn : ℕ → X → S) (F : X → S)
    {νn : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hLaw : ∀ n, MeasurePreserving (Fn n) (μn n : Measure X) (νn n : Measure S))
    (hLimitLaw : MeasurePreserving F (μ : Measure X) (ν : Measure S))
    (bad : Set X) (hNull : (μ : Measure X) bad = 0)
    (hSeq : ∀ (k : ℕ → ℕ) (x : ℕ → X) (y : X), Tendsto k atTop atTop →
      Tendsto x atTop (𝓝 y) → y ∉ bad → Tendsto (fun n => Fn (k n) (x n)) atTop (𝓝 (F y))) :
    Tendsto νn atTop (𝓝 ν) := by
  refine tendsto_of_forall_isClosed_limsup_le' (fun C hC => ?_)
  let E (n : ℕ) := Fn n ⁻¹' C
  let L := (F ⁻¹' C) ∪ bad
  have hL : (μ : Measure X).real L ≤ (ν : Measure S).real C := by
    have H := measureReal_union_le (μ := (μ : Measure X)) (F ⁻¹' C) bad
    rw [← map_measureReal_apply hLimitLaw.measurable hC.measurableSet, hLimitLaw.map_eq] at H
    simpa only [measureReal_def, hNull, ENNReal.toReal_zero, add_zero] using H
  have H (k : ℕ → ℕ) (x : ℕ → X) (y : X) (hk : Tendsto k atTop atTop)
      (hx : Tendsto (fun n => id (x n)) atTop (𝓝 y))
      (hX : ∀ n, x n ∈ E (k n)) : y ∈ L := by
    by_cases h : y ∈ bad
    · exact Or.inr h
    · exact Or.inl (hC.mem_of_tendsto (hSeq k x y hk hx h) (Eventually.of_forall hX))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hev := eventually_measureReal_lt_of_closedStateTail (fun n => (μn n : Measure X)) hWeak
    (fun _ => id) (fun n => MeasurePreserving.id (μn n : Measure X)) E L H
    (show (0 : ℝ) < ε from NNReal.coe_pos.mpr hε)
  have he : ∀ᶠ n in atTop, (νn n : Measure S) C ≤ (ν : Measure S) C + (ε : ℝ≥0∞) := by
    filter_upwards [hev] with n hn
    have Hn : (μn n : Measure X).real (E n) = (νn n : Measure S).real C := by
      change (μn n : Measure X).real (Fn n ⁻¹' C) = _
      rw [← map_measureReal_apply (hLaw n).measurable hC.measurableSet, (hLaw n).map_eq]
    rw [Hn] at hn
    have hreal : (νn n : Measure S).real C ≤ (ν : Measure S).real C + (ε : ℝ) :=
      by linarith only [hn, hL]
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add measureReal_nonneg (by positivity),
      measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (νn n : Measure S) C),
      ENNReal.ofReal_toReal (measure_ne_top (ν : Measure S) C),
      ENNReal.ofReal_coe_nnreal] at hh
    exact hh
  exact (limsup_le_limsup he).trans_eq (limsup_const _)

/-- Uniform small clock displacement and uniform evaluation alignment
are the deterministic data used from J1 convergence. The arbitrary
time maps need be merely invertible for this conclusion. -/
theorem tendsto_at_varying_clock_of_uniform_alignment
    {Time S : Type*} [PseudoMetricSpace Time] [PseudoMetricSpace S]
    (x : ℕ → Time → S) (y : Time → S) (clock : ℕ → Time ≃ Time)
    {t : ℕ → Time} {τ : Time} (ht : Tendsto t atTop (𝓝 τ)) (hy : ContinuousAt y τ)
    (hAlign : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
      dist (clock n s) s < ε ∧ dist (x n (clock n s)) (y s) < ε) :
    Tendsto (fun n => x n (t n)) atTop (𝓝 (y τ)) := by
  let s (n : ℕ) := (clock n).symm (t n)
  have hs : Tendsto s atTop (𝓝 τ) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hAlign (ε/2) (by positivity), Metric.tendsto_nhds.mp ht (ε/2) (by positivity)]
      with n h1 h2
    have h3 := (h1 (s n)).1
    have hs' : clock n (s n) = t n := (clock n).apply_symm_apply _
    rw [hs', dist_comm] at h3
    exact (dist_triangle (s n) (t n) τ).trans_lt (by linarith only [h2,h3])
  have hyS := hy.tendsto.comp hs
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [hAlign (ε/2) (by positivity), Metric.tendsto_nhds.mp hyS (ε/2) (by positivity)]
    with n h1 h2
  have h3 := (h1 (s n)).2
  have hs' : clock n (s n) = t n := (clock n).apply_symm_apply _
  rw [hs'] at h3
  change dist (y (s n)) (y τ) < ε/2 at h2
  exact (dist_triangle (x n (t n)) (y (s n)) (y τ)).trans_lt (by linarith only [h2,h3])

#print axioms tendsto_probabilityMeasure_of_varying_map
#print axioms tendsto_at_varying_clock_of_uniform_alignment

end KiwiLean.R404
