import KiwiLean.R404.ReservoirRecords
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! FISHER §3: a dominated coupling with positive phase separation
forces a strict characteristic gap. All assumptions concern the coupling;
the geometric construction of that coupling is not asserted here. -/

noncomputable section

open MeasureTheory Set Filter Function Complex
open scoped ENNReal Real

namespace KiwiLean.R404

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integrable_phase_sq_distance {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℕ} (hX : Measurable X) (θ : ℝ) (z : ℂ) :
    Integrable (fun ω => ‖latticePhase θ (X ω) - z‖ ^ 2) μ := by
  have hm : Measurable (fun ω => ‖latticePhase θ (X ω) - z‖ ^ 2) :=
    (((measurable_of_countable (latticePhase θ)).comp hX).sub measurable_const).norm.pow_const 2
  refine (integrable_const ((1 + ‖z‖) ^ 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_latticePhase])

private theorem phase_variance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ} (hX : Measurable X) (θ : ℝ) :
    let z := ∫ ω, latticePhase θ (X ω) ∂μ
    (∫ ω, ‖latticePhase θ (X ω) - z‖ ^ 2 ∂μ) = 1 - ‖z‖ ^ 2 := by
  intro z
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ z
  have hi := integrable_latticePhase (μ := μ) hX θ
  have hL : Integrable (fun ω => L (latticePhase θ (X ω))) μ := L.integrable_comp hi
  have hmean : (∫ ω, L (latticePhase θ (X ω)) ∂μ) = ‖z‖ ^ 2 := by
    rw [L.integral_comp_comm hi]
    change inner ℝ z z = _
    exact real_inner_self_eq_norm_sq z
  have ident (ω : Ω) : ‖latticePhase θ (X ω) - z‖ ^ 2 =
      (1 - 2 * L (latticePhase θ (X ω))) + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_latticePhase, one_pow, real_inner_comm]
    rfl
  simp_rw [ident]
  have hD : Integrable (fun ω => 1 - 2 * L (latticePhase θ (X ω))) μ :=
    (integrable_const 1).sub (hL.const_mul 2)
  have he : (∫ ω, 1 - 2 * L (latticePhase θ (X ω)) ∂μ) =
      (∫ _ω : Ω, (1 : ℝ) ∂μ) - ∫ ω, 2 * L (latticePhase θ (X ω)) ∂μ :=
    integral_sub (integrable_const 1) (hL.const_mul 2)
  rw [integral_add hD (integrable_const _), he, integral_const_mul, hmean]
  simp
  ring

private theorem phase_sq_distance_le_of_dom {μ : Measure Ω} [IsFiniteMeasure μ]
    {X X' : Ω → ℕ} (hX : Measurable X) (hX' : Measurable X') (θ : ℝ) (z : ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hdom : μ.map X' ≤ ENNReal.ofReal C • μ.map X) :
    (∫ ω, ‖latticePhase θ (X' ω) - z‖ ^ 2 ∂μ) ≤
      C * ∫ ω, ‖latticePhase θ (X ω) - z‖ ^ 2 ∂μ := by
  let f (n : ℕ) := ‖latticePhase θ n - z‖ ^ 2
  have hm : Measurable f := measurable_of_countable f
  have hf : Integrable f (μ.map X) :=
    (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).mpr
      (integrable_phase_sq_distance hX θ z)
  have he := integral_mono_measure hdom (Eventually.of_forall fun n => sq_nonneg _) 
    (hf.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
    integral_map hX'.aemeasurable hm.aestronglyMeasurable,
    integral_map hX.aemeasurable hm.aestronglyMeasurable] at he
  exact he

/-- FISHER (7) from a dominated coupling that separates the two phases
in mean square. This does not require independence of X and X'. -/
theorem phase_gap_of_squared_separation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X X' : Ω → ℕ} (hX : Measurable X) (hX' : Measurable X') (θ : ℝ)
    {C δ : ℝ} (hC : 0 ≤ C) (hdom : μ.map X' ≤ ENNReal.ofReal C • μ.map X)
    (sep : δ ≤ ∫ ω, ‖latticePhase θ (X ω) - latticePhase θ (X' ω)‖ ^ 2 ∂μ) :
    ‖∫ ω, latticePhase θ (X ω) ∂μ‖ ≤ Real.exp (-(δ / (4 * (1 + C)))) := by
  let z := ∫ ω, latticePhase θ (X ω) ∂μ
  let f (ω : Ω) := ‖latticePhase θ (X ω) - z‖ ^ 2
  let g (ω : Ω) := ‖latticePhase θ (X' ω) - z‖ ^ 2
  have hf : Integrable f μ := integrable_phase_sq_distance hX θ z
  have hg : Integrable g μ := integrable_phase_sq_distance hX' θ z
  have hi : Integrable (fun ω => ‖latticePhase θ (X ω) - latticePhase θ (X' ω)‖ ^ 2) μ := by
    have hm := ((measurable_of_countable (latticePhase θ)).comp hX).sub
      ((measurable_of_countable (latticePhase θ)).comp hX')
    refine (integrable_const ((2 : ℝ)^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans_eq (by simp [norm_latticePhase]; norm_num)
  have hab (u v : ℂ) : ‖u-v‖ ^ 2 ≤ 2 * (‖u-z‖ ^ 2 + ‖v-z‖ ^ 2) := by
    have h : ‖u-v‖ ≤ ‖u-z‖ + ‖v-z‖ := by
      rw [show u-v = (u-z) - (v-z) by abel]
      exact norm_sub_le _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖u-z‖ - ‖v-z‖)])
  have hsep : δ ≤ 2 * (1 + C) * (1 - ‖z‖ ^ 2) := by
    refine sep.trans ((integral_mono hi ((hf.add hg).const_mul 2)
      (fun ω => hab (latticePhase θ (X ω)) (latticePhase θ (X' ω)))).trans ?_)
    rw [integral_const_mul]
    change 2 * (∫ ω, f ω + g ω ∂μ) ≤ _
    rw [integral_add hf hg]
    have hv : (∫ ω, f ω ∂μ) = 1 - ‖z‖ ^ 2 := phase_variance hX θ
    have hgg : (∫ ω, g ω ∂μ) ≤ C * ∫ ω, f ω ∂μ :=
      phase_sq_distance_le_of_dom hX hX' θ z hC hdom
    rw [hv] at hgg ⊢
    linarith
  have hp : (0 : ℝ) < 2 * (1 + C) := by positivity
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  have ha := (div_le_iff₀ hp).mpr (hsep.trans_eq (mul_comm _ _))
  calc
    ‖z‖ ^ 2 ≤ 1 - δ / (2 * (1 + C)) := by linarith
    _ ≤ Real.exp (-(δ / (2 * (1 + C)))) := by
      linarith [Real.add_one_le_exp (-(δ / (2 * (1 + C))))]
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [show 1 + C ≠ 0 by positivity]
      ring

/-- A compact phase window bounded away from 0 and outside any further
full turn yields a uniform positive separation. -/
theorem uniform_phase_separation {b : ℝ} (hb : 0 < b) (hπ : b ≤ π) :
    ∃ ε > 0, ∀ u : ℝ, b ≤ |u| → |u| ≤ π →
      ε ≤ ‖Complex.exp ((u : ℂ) * I) - 1‖ ^ 2 := by
  let K := {u : ℝ | b ≤ |u| ∧ |u| ≤ π}
  let f (u : ℝ) := ‖Complex.exp ((u : ℂ) * I) - 1‖ ^ 2
  have hK : IsCompact K := by
    have he : K = Icc (-π) π ∩ {u : ℝ | b ≤ |u|} := by
      ext u
      change (b ≤ |u| ∧ |u| ≤ π) ↔ _
      simp only [abs_le, mem_inter_iff, mem_Icc, mem_ofPred_eq]
      tauto
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hne : K.Nonempty := ⟨π, by simp only [K, mem_ofPred_eq, abs_of_pos Real.pi_pos]; exact ⟨hπ, le_rfl⟩⟩
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hn : Complex.exp ((u : ℂ) * I) ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    have hEq : u = (m : ℝ) * (2 * π) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hm
    have h := hu.2
    rw [hEq, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h
    have hm' : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hm'' : |m| < 1 := by exact_mod_cast hm'
    have hm0 : m = 0 := by
      have hh := abs_lt.mp hm''
      omega
    rw [hm0, Int.cast_zero, zero_mul] at hEq
    have hlo := hu.1
    rw [hEq, abs_zero] at hlo
    exact hb.not_ge hlo
  refine ⟨f u, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _, ?_⟩
  exact fun v hv hv' => hmin (show v ∈ K from ⟨hv, hv'⟩)

theorem norm_phase_dist_eq (θ : ℝ) (x y : ℕ) :
    ‖latticePhase θ x - latticePhase θ y‖ =
      ‖Complex.exp (((θ * ((x : ℝ) - (y : ℝ)) : ℝ) : ℂ) * I) - 1‖ := by
  let v : ℂ := Complex.exp (((θ * ((x : ℝ) - (y : ℝ)) : ℝ) : ℂ) * I)
  have he : v * latticePhase θ y = latticePhase θ x := by
    unfold v latticePhase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hu : latticePhase θ x - latticePhase θ y = (v - 1) * latticePhase θ y := by
    rw [sub_mul, one_mul, he]
  rw [hu, norm_mul, norm_latticePhase, mul_one]

/-- Every dominated coupling with positive mass on the phase window
gets the same characteristic gap, independent of the underlying law. -/
theorem uniform_phase_gap_of_dominated_couplings {b C δ : ℝ}
    (hb : 0 < b) (hπ : b ≤ π) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X X' : Ω → ℕ}, Measurable X → Measurable X' →
      μ.map X' ≤ ENNReal.ofReal C • μ.map X →
      ∀ θ : ℝ, δ ≤ μ.real {ω | b ≤ |θ * (((X ω : ℕ) : ℝ) - ((X' ω : ℕ) : ℝ))| ∧
        |θ * (((X ω : ℕ) : ℝ) - ((X' ω : ℕ) : ℝ))| ≤ π} →
      ‖∫ ω, latticePhase θ (X ω) ∂μ‖ ≤ Real.exp (-κ) := by
  obtain ⟨ε, hε, hsep⟩ := uniform_phase_separation hb hπ
  refine ⟨ε * δ / (4 * (1 + C)), by positivity, ?_⟩
  intro Ω _ μ _ X X' hX hX' hdom θ hcut
  let h (ω : Ω) := |θ * ((X ω : ℝ) - (X' ω : ℝ))|
  let A := {ω : Ω | b ≤ h ω ∧ h ω ≤ π}
  have hh : Measurable h := continuous_abs.measurable.comp
    (measurable_const.mul
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hX).sub
        ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hX')))
  have hA : MeasurableSet A := (measurableSet_le measurable_const hh).inter
    (measurableSet_le hh measurable_const)
  apply phase_gap_of_squared_separation hX hX' θ hC hdom
  calc
    ε * δ ≤ ε * μ.real A := mul_le_mul_of_nonneg_left hcut hε.le
    _ = ∫ ω in A, ε ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in A, ‖latticePhase θ (X ω) - latticePhase θ (X' ω)‖ ^ 2 ∂μ := by
      refine setIntegral_mono_on (integrable_const _) ?_ hA (fun ω hw => ?_)
      · have hm := ((measurable_of_countable (latticePhase θ)).comp hX).sub
          ((measurable_of_countable (latticePhase θ)).comp hX')
        refine (integrable_const ((2 : ℝ)^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (norm_sub_le _ _).trans_eq (by rw [norm_latticePhase, norm_latticePhase]; norm_num)
      · rw [norm_phase_dist_eq]
        exact hsep _ hw.1 hw.2
    _ ≤ _ := by
      apply setIntegral_le_integral _ (Eventually.of_forall fun ω => sq_nonneg _)
      have hm := ((measurable_of_countable (latticePhase θ)).comp hX).sub
        ((measurable_of_countable (latticePhase θ)).comp hX')
      refine (integrable_const ((2 : ℝ)^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans_eq (by rw [norm_latticePhase, norm_latticePhase]; norm_num)

#print axioms phase_gap_of_squared_separation
#print axioms uniform_phase_gap_of_dominated_couplings

end KiwiLean.R404
