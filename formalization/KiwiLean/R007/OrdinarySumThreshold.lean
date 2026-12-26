import KiwiLean.R007.OrdinarySumReplacement

/-! The sum mark may be replaced even inside a dependent event. The
error is relative to the retained wall and uniform in the threshold. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

theorem third_sheet_price {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) (m : ℕ) (D : Set Ω) :
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    Q.real {z | z.1.2 ∈ D} = P.real A * P.real D := by
  intro Q
  have E : {z : PermanentSample Ω m | z.1.2 ∈ D} = (univ ×ˢ D) ×ˢ univ := by ext z; simp
  have U : ((P.restrict A).prod P).real univ = P.real A := by
    rw [← Set.univ_prod_univ,measureReal_prod_prod,measureReal_restrict_apply_univ,probReal_univ,mul_one]
  rw [E,measureReal_prod_prod,measureReal_prod_prod,
    U,probReal_univ,mul_one]

theorem sum_unit_strip {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m : ℕ} {M θ δ : ℝ} (pos : 0 < ‖sumTail m M‖) (tp : 0 < θ) (dp : 0 < δ) (s : ℝ) :
    P.real {z | |sumAmplitude θ * J (sumUnit m M) z - s| ≤ δ} ≤ 2 * δ / sumAmplitude θ := by
  have e : ‖sumUnit m M‖₊ = 1 := by
    apply NNReal.coe_injective
    change ‖sumUnit m M‖ = 1
    rw [sumUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  have W : MeasurePreserving (⇑(J (sumUnit m M))) P (gaussianReal 0 1) :=
    ⟨eval_meas J _, by simpa only [e, one_pow] using (law (sumUnit m M)).map_eq⟩
  let S : Set ℝ := {x | |sumAmplitude θ * x - s| ≤ δ}
  have me : MeasurableSet S := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_const.mul measurable_id).sub_const s)) measurable_const
  have ap := sumAmplitude_pos tp
  apply (W.measureReal_preimage me.nullMeasurableSet).trans_le
  apply standard_diameter (by positivity)
  intro x hx y hy _
  change |sumAmplitude θ * x - s| ≤ δ at hx
  change |sumAmplitude θ * y - s| ≤ δ at hy
  rw [le_div_iff₀ ap]
  linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2]

theorem sum_threshold_replacement {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m : ℕ → ℕ} {M : ℕ → ℝ} {θ ε : ℝ}
    (ml : Tendsto m atTop atTop) (mp : ∀ n, 0 < M n)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (ep : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Set.Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ (B : Set (PermanentSample Ω (m n))) (s : ℝ),
      let A := {z : Ω | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms (m n))
      let F := fun z => (permanentGibbsPair J hm (mp n) lim z).swap
      |Q.real (B ∩ {z | s ≤ wingTotal (M n) (mp n) (F z)}) -
        Q.real (B ∩ {z | s ≤ sumAmplitude θ * J (sumUnit (m n) (M n)) z.1.2})| ≤
        ε * P.real A := by
  let δ := ε * sumAmplitude θ / 4
  have ap := sumAmplitude_pos tp
  have dp : 0 < δ := by dsimp only [δ]; positivity
  have small : 0 < ε/4 := by positivity
  have large := tendsto_atTop_mono' atTop cap (tendsto_natCast_atTop_atTop.comp ml)
  have tail := sum_tail_limit mp large cap heat tp
  have raw := permanent_sum_replacement J law (half_pos dp) small
  have norm := sum_sensor_tail J ml mp cap heat tp (half_pos dp) small
  filter_upwards [ml.eventually raw, norm, tail.eventually (lt_mem_nhds
    (sqrt_pos.mpr (clock_positive tp)))] with n raw norm pos
  intro hm lim ι _ t h T time times levels B s A Q F
  let X := fun z => wingTotal (M n) (mp n) (F z)
  let Y := fun z : Ω => sumAmplitude θ * J (sumUnit (m n) (M n)) z
  let Z := fun z : Ω => sqrt 2 * (sumRead J (m n) (M n) z / sqrt (M n))
  have a : Q.real {z | δ/2 < |X z - Z z.1.2|} ≤ P.real A * (ε/4) :=
    raw hm (mp n) lim t h time le_rfl times levels
  have b : Q.real {z | δ/2 < |Z z.1.2 - Y z.1.2|} ≤ P.real A * (ε/4) :=
    (third_sheet_price P A (m n) {z | δ/2 < |Z z - Y z|}).trans_le
      (mul_le_mul_of_nonneg_left norm measureReal_nonneg)
  have c : Q.real {z | |Y z.1.2 - s| ≤ δ} ≤ P.real A * (2 * δ / sumAmplitude θ) :=
    (third_sheet_price P A (m n) {z | |Y z - s| ≤ δ}).trans_le
      (mul_le_mul_of_nonneg_left (sum_unit_strip law pos tp dp s) measureReal_nonneg)
  have d : Q.real {z | δ < |(Y z.1.2 - s) - (X z - s)|} ≤ P.real A * (ε/4) + P.real A * (ε/4) := by
    refine (measureReal_mono ?_ (measure_ne_top Q _)).trans
      ((measureReal_union_le _ _).trans (add_le_add a b))
    intro z bad
    rw [Set.mem_ofPred,sub_sub_sub_cancel_right,abs_sub_comm] at bad
    by_cases h : δ/2 < |X z - Z z.1.2|
    · exact Or.inl h
    · exact Or.inr (show δ/2 < |Z z.1.2 - Y z.1.2| by
        linarith only [not_lt.mp h, bad.trans_le (abs_sub_le (X z) (Z z.1.2) (Y z.1.2))])
  have H := scalar_sign_replacement Q (fun z => X z - s) (fun z => Y z.1.2 - s) B dp.le d c
  simp only [sub_nonneg] at H
  exact H.trans_eq (by unfold δ; field_simp [ap.ne']; ring)

#print axioms sum_threshold_replacement
end KiwiLean.R007.Gaussian
