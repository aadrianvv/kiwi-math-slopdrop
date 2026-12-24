import KiwiLean.S0005.CutFuture

/-! # A zero-one law for events determined arbitrarily early

At each time we allow a representative of the event modulo null sets.
This lets a global avoidance condition be removed on a vanishing tail. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ} {A : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem window_version (h : Brownian μ W) {s : ℝ} (hs : 0 ≤ s) (p : Past W s A) :
    ∃ B, MeasurableSet[window W 0 s] B ∧ B =ᵐ[μ] A := by
  obtain ⟨C,mC,rfl⟩ := p
  let f (ω : Ω) (u : ℝ) := history W s ω u - W 0 ω
  have mf : Measurable[window W 0 s] f := by
    let := window W 0 s
    refine Measurable.of_eval fun u => ?_
    have l : max 0 (min s u) ∈ Icc (0:ℝ) s :=
      ⟨le_max_left ..,max_le hs (min_le_left ..)⟩
    exact win_diff (W:=W) l ⟨le_rfl,hs⟩
  refine ⟨_,mf mC,?_⟩
  filter_upwards [h.start] with ω hw
  have e : f ω = history W s ω := by funext u; simp [f,hw]
  exact propext (by simp [e])

private theorem early_indep (h : Brownian μ W) {s : ℝ} (hs : 0 < s) (ht : s < 1)
    (p : ∃ B, Past W s B ∧ B =ᵐ[μ] A) :
    Indep (window W s 1) (MeasurableSpace.comap (A.indicator (fun _ => (1:ℝ))) inferInstance) μ := by
  classical
  obtain ⟨B,hB,e⟩ := p
  obtain ⟨C,mC,e'⟩ := window_version h hs.le hB
  have i := (win_indep h (a:=0) (b:=s) le_rfl le_rfl hs.le ht le_rfl).symm
  have f : Measurable[window W 0 s] (C.indicator (fun _ => (1:ℝ))) :=
    measurable_const.indicator mC
  have j := indep_of_indep_of_le_right i f.comap_le
  let : MeasurableSpace Ω := window W s 1
  have law : @IndepFun Ω Ω ℝ mΩ _ _ id (C.indicator (fun _ => (1:ℝ))) μ := by
    change Indep (MeasurableSpace.comap id (window W s 1)) _ μ
    rwa [MeasurableSpace.comap_id]
  have eq : C.indicator (fun _ => (1:ℝ)) =ᵐ[μ] A.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [e'.trans e] with ω hw
    simp [indicator,show ω ∈ C ↔ ω ∈ A from iff_of_eq hw]
  have r := law.congr (EventuallyEq.rfl) eq
  change Indep (MeasurableSpace.comap id (window W s 1))
    (MeasurableSpace.comap (A.indicator (fun _ => (1:ℝ))) inferInstance) μ at r
  rwa [MeasurableSpace.comap_id] at r

theorem germ_full (h : Brownian μ W) (p : Past W 1 A)
    (early : ∀ s ∈ Ioo (0:ℝ) 1, ∃ B, Past W s B ∧ B =ᵐ[μ] A) (pos : 0 < μ.real A) :
    ∀ᵐ ω ∂μ, ω ∈ A := by
  classical
  let f := A.indicator (fun _ => (1:ℝ))
  have m : Measurable f := measurable_const.indicator (p.meas h)
  have i : Indep (laterIncrements W) (MeasurableSpace.comap f inferInstance) μ :=
    indep_iSup_of_monotone
      (fun n => early_indep h (offset_pos n) (offset_lt n)
        (early _ ⟨offset_pos n,offset_lt n⟩))
      (fun n => win_le h _ _) m.comap_le (inc_mono W)
  have j : IndepFun (observed W) f μ :=
    indep_of_indep_of_le_left i (observed_meas W).comap_le
  have k := j.congr (observed_eq h) EventuallyEq.rfl
  have y : MeasurableSet[MeasurableSpace.comap f inferInstance] A := by
    refine ⟨{1},measurableSet_singleton _,?_⟩
    ext ω
    by_cases hw : ω ∈ A <;> simp [f,hw]
  have id := real_indep k p y
  rw [inter_self] at id
  have eq : μ.real A = 1 := mul_left_cancel₀ pos.ne' (id.symm.trans (mul_one _).symm)
  rw [ae_iff]
  change μ Aᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  have b := measureReal_add_measureReal_compl (μ:=μ) (p.meas h)
  rw [eq,probReal_univ] at b
  linarith

#print axioms germ_full
end KiwiLean.S0005.Cut
