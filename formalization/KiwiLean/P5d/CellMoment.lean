import KiwiLean.P5d.CellCount

/-! Portmanteau at a fixed mesh. Integer superlevel sets, rather than a
continuity assumption on cell configurations, control the second moment.
The finite layer formula also works for other bounded grid statistics. -/
namespace KiwiLean.P5d
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

section Layers
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {X : Ω → ℕ} {φ : ℕ → ℝ}

omit [MeasurableSpace Ω] in
private theorem layer_formula (hX : ∀ x, X x ≤ N) (hφ : φ 0 = 0) :
    (fun x ↦ φ (X x)) = fun x ↦ ∑ i ∈ range N,
      {y | i+1 ≤ X y}.indicator (fun _ ↦ φ (i+1)-φ i) x := by
  funext x
  have he : (range N).filter (fun i ↦ i+1 ≤ X x) = range (X x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := hX x
    omega
  simp only [Set.indicator,Set.mem_ofPred_eq]
  rw [← sum_filter,he,sum_range_sub,hφ,sub_zero]

theorem integrable_layers (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ x, X x ≤ N) (hS : ∀ r, MeasurableSet {x | r ≤ X x}) (hφ : φ 0 = 0) :
    Integrable (fun x ↦ φ (X x)) μ := by
  rw [layer_formula hX hφ]
  exact integrable_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (hS (i+1)))

theorem integral_layers (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ x, X x ≤ N) (hS : ∀ r, MeasurableSet {x | r ≤ X x}) (hφ : φ 0 = 0) :
    (∫ x, φ (X x) ∂μ) =
      ∑ i ∈ range N, μ.real {x | i+1 ≤ X x} * (φ (i+1)-φ i) := by
  rw [layer_formula hX hφ,integral_finsetSum]
  · refine sum_congr rfl ?_
    intro i _
    rw [integral_indicator_const _ (hS (i+1)),smul_eq_mul]
  · exact fun i _ ↦ (integrable_const _).indicator (hS (i+1))
end Layers

private theorem eventual_sum_upper (s : Finset ℕ) {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (h : ∀ i ∈ s, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, u n i ≤ v i + δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∑ i ∈ s, u n i ≤ (∑ i ∈ s, v i) + ε := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall (fun _ ↦ by simpa using hε.le)
  | @insert a s ha ih =>
    intro ε hε
    have hh := half_pos hε
    filter_upwards [h a (mem_insert_self _ _) _ hh,
      ih (fun i hi ↦ h i (mem_insert_of_mem hi)) _ hh] with n hn hs
    rw [sum_insert ha,sum_insert ha]
    linarith only [hn,hs]

section Weak
variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {ν : ℕ → ProbabilityMeasure Ω}

theorem eventual_closed_bound (hν : Tendsto ν atTop (𝓝 μ)) {F : Set Ω} (hF : IsClosed F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (ν n : Measure Ω).real F ≤ (μ : Measure Ω).real F + δ := by
  have hs := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hF
  have ha : (μ : Measure Ω) F < ENNReal.ofReal ((μ : Measure Ω).real F + δ) := by
    calc
      _ = ENNReal.ofReal ((μ : Measure Ω).real F) := by rw [ofReal_measureReal]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos measureReal_nonneg hδ)).mpr
        (lt_add_of_pos_right _ hδ)
  filter_upwards [eventually_lt_of_limsup_lt (hs.trans_lt ha)] with n hn
  exact (ENNReal.toReal_lt_of_lt_ofReal hn).le

/-- Weak convergence against any bounded natural statistic whose
superlevel sets are closed. No zero-boundary assumption is used. -/
theorem eventual_layers_upper (hν : Tendsto ν atTop (𝓝 μ))
    {N : ℕ} {X : Ω → ℕ} (hX : ∀ x, X x ≤ N) (hS : ∀ r, IsClosed {x | r ≤ X x})
    {φ : ℕ → ℝ} (hφ : φ 0 = 0) (hm : Monotone φ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ x, φ (X x) ∂(ν n : Measure Ω)) ≤ (∫ x, φ (X x) ∂(μ : Measure Ω)) + ε := by
  simp_rw [integral_layers _ hX (fun r ↦ (hS r).measurableSet) hφ]
  apply eventual_sum_upper
  intro i _ δ hδ
  let w := φ (i+1) - φ i
  have hw : 0 ≤ w := sub_nonneg.mpr (hm (Nat.le_succ i))
  have hw' : 0 < w + 1 := by positivity
  filter_upwards [eventual_closed_bound hν (hS (i+1)) (div_pos hδ hw')] with n hn
  have hh := mul_le_mul_of_nonneg_right hn hw
  have hd := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : w ≤ w+1)
    (div_pos hδ hw').le
  rw [div_mul_cancel₀ _ hw'.ne'] at hd
  rw [add_mul] at hh
  exact hh.trans (add_le_add le_rfl hd)
end Weak

variable {d : ℕ}

def cellMean (N : ℕ) (μ : ProbabilityMeasure (WalkPath d)) :=
  ∫ f, (count N f:ℝ) ∂(μ : Measure (WalkPath d))

def cellSecond (N : ℕ) (μ : ProbabilityMeasure (WalkPath d)) :=
  ∫ f, (count N f:ℝ)^2 ∂(μ : Measure (WalkPath d))

theorem count_sq_integrable (N : ℕ) (μ : Measure (WalkPath d)) [IsFiniteMeasure μ] :
    Integrable (fun f ↦ (count N f:ℝ)^2) μ :=
  integrable_layers (φ := fun k ↦ (k:ℝ)^2) μ (count_le N)
    (fun r ↦ (count_closed N r).measurableSet) (by norm_num)

/-- The fixed-scale cell moment estimate in the upper transfer. -/
theorem cellSecond_upper (N : ℕ) {μ : ProbabilityMeasure (WalkPath d)}
    {ν : ℕ → ProbabilityMeasure (WalkPath d)} (hν : Tendsto ν atTop (𝓝 μ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, cellSecond N (ν n) ≤ cellSecond N μ + ε := by
  exact eventual_layers_upper (φ := fun k ↦ (k:ℝ)^2) hν (count_le N) (count_closed N)
    (by norm_num) (fun _ _ h ↦ pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) _)

theorem limsup_cellSecond (N : ℕ) {μ : ProbabilityMeasure (WalkPath d)}
    {ν : ℕ → ProbabilityMeasure (WalkPath d)} (hν : Tendsto ν atTop (𝓝 μ)) :
    limsup (fun n ↦ cellSecond N (ν n)) atTop ≤ cellSecond N μ := by
  have he := cellSecond_upper N hν
  have hhi : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ cellSecond N (ν n)) :=
    ⟨_,eventually_map.mpr (he 1 one_pos)⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ cellSecond N (ν n)) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)))⟩
  refine (limsup_le_iff hlo.isCoboundedUnder_le hhi).mpr ?_
  intro b hb
  filter_upwards [he ((b-cellSecond N μ)/2) (by linarith)] with n hn
  linarith only [hn,hb]

#print axioms eventual_layers_upper
#print axioms limsup_cellSecond
end
end KiwiLean.P5d
