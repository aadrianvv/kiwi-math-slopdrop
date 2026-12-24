import KiwiLean.S0005.CutBarrier

/-! S0005. Borel tests on standardized increments over an interval.
All path constraints use countably many fixed evaluation times. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

abbrev Curve := ℝ → ℂ

def occurs (W : ℝ → Ω → ℂ) (a b : ℝ) (A : Set Curve) :=
  history (segment W a b) 1 ⁻¹' A

def tube (x y r : ℝ) : Set Curve := {p | ∀ n : ℕ,
  |(p (grid n)).re - x * (grid n : ℝ)| ≤ r ∧ |(p (grid n)).im - y * (grid n : ℝ)| ≤ r}

theorem tube_meas (x y r : ℝ) : MeasurableSet (tube x y r) := by
  simp only [tube,ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  simp only [ofPred_and]
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

theorem tube_criterion {x y r : ℝ} {p : ℝ → ℂ} (hp : Continuous p) (h : p ∈ tube x y r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |(p t).re - x*t| ≤ r ∧ |(p t).im - y*t| ≤ r := by
  let S := {z : ℝ | |(p z).re - x*z| ≤ r ∧ |(p z).im - y*z| ≤ r}
  have c : IsClosed S := by
    simp only [S,ofPred_and]
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have f : Ico (0:ℝ) 1 ⊆ S := by
    intro z hz
    exact grid_dense.induction_on (p:=fun u => (u:ℝ) ∈ S) ⟨z,hz⟩
      (c.preimage continuous_subtype_val) h
  have g := closure_minimal f c
  rw [closure_Ico zero_lt_one.ne] at g
  exact g ht

theorem occurs_meas {a b : ℝ} (hab : a ≤ b) {A : Set Curve} (ha : MeasurableSet A) :
    MeasurableSet[window W a b] (occurs W a b A) :=
  win_segment W hab ha

theorem seg_value (W : ℝ → Ω → ℂ) (ω : Ω) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    W t ω - W a ω = (Real.sqrt (b-a):ℂ) *
      history (segment W a b) 1 ω ((t-a)/(b-a)) := by
  have hu : (t-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩
  rw [history_eval hu,segment,mul_div_cancel₀ _ (sub_pos.mpr hab).ne',add_sub_cancel,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne')]

theorem seg_end (W : ℝ → Ω → ℂ) (ω : Ω) {a b : ℝ} (hab : a < b) :
    W b ω - W a ω = (Real.sqrt (b-a):ℂ) * history (segment W a b) 1 ω 1 := by
  have h := seg_value W ω hab (t:=b) ⟨hab.le,le_rfl⟩
  rwa [div_self (sub_pos.mpr hab).ne'] at h

theorem seg_cont {ω : Ω} (h : ContinuousOn (fun s => W s ω) (Icc (0:ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Continuous (history (segment W a b) 1 ω) := by
  let T (s : ℝ) := a + (b-a)*max 0 (min 1 s)
  have H (s : ℝ) : T s ∈ Icc (0:ℝ) 1 := by
    have hu : max 0 (min 1 s) ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
    exact ⟨add_nonneg ha (mul_nonneg (sub_nonneg.mpr hab) hu.1),
      by unfold T; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hu.2)]⟩
  exact continuous_const.mul ((h.comp_continuous (f:=T) (by unfold T; fun_prop) H).sub
    continuous_const)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def mass (μ : Measure Ω) (W : ℝ → Ω → ℂ) (A : Set Curve) := μ.real (history W 1 ⁻¹' A)

theorem mass_unique {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {Z : ℝ → Λ → ℂ} (h : Brownian μ W) (k : Brownian ν Z) {A : Set Curve} (m : MeasurableSet A) :
    mass μ W A = mass ν Z A := by
  unfold mass Measure.real
  rw [←Measure.map_apply (h.history_meas 1) m,h.path_law_unique k,
    Measure.map_apply (k.history_meas 1) m]

theorem occurs_mass (h : Brownian μ W) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) {A : Set Curve} (m : MeasurableSet A) :
    μ.real (occurs W a b A) = mass μ W A :=
  mass_unique (h.segment ha hab hb) h m

omit [IsProbabilityMeasure μ] in
theorem pos_real {A : Set Ω} [IsFiniteMeasure μ] : 0 < μ.real A ↔ 0 < μ A :=
  ⟨fun h => pos_of_ne_zero (fun e => by simp [Measure.real,e] at h),
    fun h => ENNReal.toReal_pos h.ne' (measure_ne_top μ _)⟩

omit [IsProbabilityMeasure μ] in
theorem restrict_positive {A : Set Ω} {J : Type*} [Countable J] (ha : 0 < μ A) (B : J → Set Ω)
    (cover : ∀ᵐ ω ∂μ, ω ∈ A → ∃ j, ω ∈ B j) : ∃ j, 0 < μ (A ∩ B j) := by
  apply exists_measure_pos_of_not_measure_iUnion_null
  apply ne_of_gt
  refine lt_of_lt_of_le ha (measure_mono_ae ?_)
  filter_upwards [cover] with ω hw ha'
  obtain ⟨i,hi⟩ := hw ha'
  exact mem_iUnion.mpr ⟨i,ha',hi⟩

theorem bounded_part (h : Brownian μ W) {A : Set Curve} (p : 0 < mass μ W A) :
    ∃ r : ℕ, 0 < mass μ W (A ∩ tube 0 0 r) := by
  unfold mass at *
  simp_rw [pos_real,preimage_inter]
  apply restrict_positive (pos_real.mp p)
  filter_upwards [h.continuous] with ω hw _
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨n,fun i => ?_⟩
  have hi := Ico_subset_Icc_self (grid i).2
  simp only [history_eval hi,zero_mul,sub_zero]
  have z := (hC _ hi).trans hn.le
  exact ⟨(Complex.abs_re_le_norm _).trans z,(Complex.abs_im_le_norm _).trans z⟩

#print axioms bounded_part
end KiwiLean.S0005.Cut
