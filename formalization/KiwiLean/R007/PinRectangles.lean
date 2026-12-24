import KiwiLean.R007.PinEvents
import KiwiLean.R007.CausalRectangle
/-! Unconditional box probabilities on the designated causal endpoints have
one common normalized survival rate. Every open interval is accessible in
either endpoint projection inside the negative half-space, regardless of
the sign of the desired projection. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology

private theorem pin_read_pos (b : State → ℝ) (cont : Continuous b) {l r : ℝ} (hlr : l<r)
    (exists_point : ∃ z, z 0 < 0 ∧ b z = (l+r)/2) :
    0 < ((noise (Fin 2)).restrict (negative readout)) (b ⁻¹' Icc l r) := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  letI : (noise (Fin 2)).IsOpenPosMeasure := by unfold noise; rw [Measure.infinitePi_eq_pi]; infer_instance
  let U := (b ⁻¹' Ioo l r) ∩ negative readout
  have negopen : IsOpen (negative readout) := isOpen_lt (continuous_apply 0) continuous_const
  have op : IsOpen U := (isOpen_Ioo.preimage cont).inter negopen
  obtain ⟨z,hz,hv⟩ := exists_point
  have ne : U.Nonempty := ⟨z,⟨by change b z ∈ Ioo l r;rw [hv];constructor <;> linarith,hz⟩⟩
  rw [Measure.restrict_apply (cont.measurable measurableSet_Icc)]
  exact (op.measure_pos _ ne).trans_le (measure_mono (inter_subset_inter_left _ (preimage_mono Ioo_subset_Icc_self)))
private theorem left_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (negative readout)) (leftRead ⁻¹' Icc l r) := by
  apply pin_read_pos leftRead (by unfold leftRead;fun_prop) h
  refine ⟨![-1,-1-(l+r)],by norm_num,?_⟩
  simp [leftRead]
  ring
private theorem right_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (negative readout)) (rightRead ⁻¹' Icc l r) := by
  apply pin_read_pos rightRead (by unfold rightRead;fun_prop) h
  refine ⟨![-1,1+(l+r)],by norm_num,?_⟩
  simp [rightRead]
  ring

def independentPinMass (a b : ℝ) : ℝ := ((gaussianReal 0 (1/2)).real (Icc a b))^2
theorem independentPinMass_pos {a b : ℝ} (h : a < b) : 0 < independentPinMass a b := by
  letI : (gaussianReal 0 (1/2)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/2 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have p := isOpen_Ioo.measure_pos (gaussianReal 0 (1/2)) (nonempty_Ioo.mpr h)
  exact pow_pos (ENNReal.toReal_pos (p.trans_le (measure_mono Ioo_subset_Icc_self)).ne' (measure_ne_top _ _)) _
theorem white_box_mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    P.real (whiteBox J t a b) = independentPinMass a b := by
  have h := (endpoints_independent law ht).measure_inter_preimage_eq_mul (Icc a b) (Icc a b) measurableSet_Icc measurableSet_Icc
  have e : whiteBox J t a b = ((J beginNoise) ⁻¹' Icc a b) ∩ ((J (endNoise t)) ⁻¹' Icc a b) := by
    ext x;exact ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i;exact h.1;exact h.2⟩
  rw [measureReal_def,e,h,ENNReal.toReal_mul,independentPinMass,pow_two]
  exact congrArg₂ (·*·) ((exterior_law law t false).measureReal_eq measurableSet_Icc)
    ((exterior_law law t true).measureReal_eq measurableSet_Icc)

/-- Strict positivity at a fixed duration, not just eventual positivity at the
Perron scale. In particular this supplies a uniform unit-block support event. -/
theorem white_rectangle_positive {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {t a b : ℝ} (ht : 0 < t) (hab : a < b) :
    0 < P.real (freeGrid J t ∩ whiteBox J t a b) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  let Z := state J' hidden
  let ν := (noise (Fin 2)).restrict (negative readout)
  let A := leftRead ⁻¹' Icc a b
  let B := rightRead ⁻¹' Icc a b
  let Q := P'.restrict (window Z readout (grid t) 0)
  let z := fun w => (Z 0 w,Z t w)
  have Apos : 0 < ν A := left_pos hab
  have Bpos : 0 < ν B := right_pos hab
  have zm : Measurable z := (state_meas J' hidden _).prodMk (state_meas J' hidden _)
  have am : MeasurableSet A := (show Measurable leftRead by unfold leftRead;fun_prop) measurableSet_Icc
  have bm : MeasurableSet B := (show Measurable rightRead by unfold rightRead;fun_prop) measurableSet_Icc
  have ac : ν.prod ν ≪ Q.map z := by
    simpa only [zero_add] using (hidden_killed L' 0 ht).equivalent.2
  have nz : Q.map z (A ×ˢ B) ≠ 0 := by
    intro h
    exact (mul_pos Apos Bpos).ne' ((Measure.prod_prod A B).symm.trans (ac h))
  rw [Measure.map_apply zm (am.prod bm)] at nz
  rw [equal_rectangle law L' ht.le]
  exact ENNReal.toReal_pos nz (measure_ne_top Q _)

theorem white_rectangle_prefactor_at {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P') {θ : ℝ}
    (R : ∀ {A B : Set State}, MeasurableSet A → MeasurableSet B →
      0 < ((noise (Fin 2)).restrict (negative readout)) A →
      0 < ((noise (Fin 2)).restrict (negative readout)) B →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => exp (θ*t) *
        (P'.restrict (window (state J' hidden) readout (grid t) 0)).real
          (((state J' hidden 0) ⁻¹' A) ∩ ((state J' hidden t) ⁻¹' B))) atTop (𝓝 c)) :
    ∀ l r : ℝ, l < r → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r) atTop (𝓝 c) := by
  intro l r h
  have ml : Measurable leftRead := by unfold leftRead; fun_prop
  have mr : Measurable rightRead := by unfold rightRead; fun_prop
  obtain ⟨d,hd,E⟩ := R (ml (measurableSet_Icc (a:=l) (b:=r))) (mr measurableSet_Icc)
    (left_pos h) (right_pos h)
  refine ⟨d / independentPinMass l r, div_pos hd (independentPinMass_pos h), (E.div_const _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [equal_rectangle law law' ht]
  rfl

theorem white_rectangle_prefactor {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P') :
    ∃ θ : ℝ, 0 ≤ θ ∧ ∀ l r : ℝ, l < r → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r) atTop (𝓝 c) := by
  obtain ⟨θ,hθ,R⟩ := stationary_rectangle_prefactor law'
  exact ⟨θ,hθ,white_rectangle_prefactor_at law law' R⟩
#print axioms white_box_mass
#print axioms white_rectangle_prefactor
end KiwiLean.R007.Gaussian
