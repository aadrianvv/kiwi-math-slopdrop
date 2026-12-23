import KiwiLean.S0006.BodyVolume
import KiwiLean.S0006.Angle

/-! S0006: the direct geometric angle and latitude estimates integrated
against the exact uniform-in-volume product-coordinate sampling law. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace ENNReal
open Set MeasureTheory MeasureTheory.Measure Metric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

noncomputable def sampleMeasure (F : Type*) [NormedAddCommGroup F] [MeasureSpace F] : Measure (ℝ × F) :=
  volume.restrict (productBody F)

lemma sample_mass : (sampleMeasure F) univ = volume (productBody F) := restrict_apply_univ _

instance sample_finite : IsFiniteMeasure (sampleMeasure F) :=
  ⟨by rw [sample_mass]; exact productBody_compact.measure_lt_top⟩

lemma sample_mass_ne_zero : sampleMeasure F univ ≠ 0 := by
  rw [sample_mass]
  exact fun h => (ne_of_gt (productBody_vol_pos (F := F))) (by simp [measureReal_def,h])

noncomputable def uniform (F : Type*) [NormedAddCommGroup F] [MeasureSpace F] : Measure (ℝ × F) :=
  (sampleMeasure F univ)⁻¹ • sampleMeasure F

instance uniform_probability : IsProbabilityMeasure (uniform F) := by
  constructor
  simp [uniform, ENNReal.inv_mul_cancel sample_mass_ne_zero (measure_ne_top (sampleMeasure F) univ)]

noncomputable def latCoeff (m : ℕ) : ℝ := 250*rho^m
noncomputable def angCoeff (m : ℕ) : ℝ := (1/2:ℝ)^m + 40*capRho^(m-1)

lemma latCoeff_nonneg (m : ℕ) : 0 ≤ latCoeff m := mul_nonneg (by norm_num) (pow_nonneg rho_pos.le _)
lemma angCoeff_nonneg (m : ℕ) : 0 ≤ angCoeff m :=
  add_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (by norm_num) (pow_nonneg capRho_pos.le _))

lemma latitudeTail_measurable : MeasurableSet (latitudeTail F) :=
  measurableSet_le ((continuous_const.mul ((continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2))).measurable)
    (continuous_fst.pow 2).measurable

/-- Lift a finite real-valued measure bound to ENNReal. -/
lemma lift_real_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : Set α} {k : ℝ}
    (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤) (hk : 0 ≤ k)
    (h : μ.real A ≤ k*μ.real B) : μ A ≤ ENNReal.ofReal k * μ B := by
  have h' := ENNReal.ofReal_le_ofReal h
  simp only [measureReal_def, ENNReal.ofReal_toReal hA, ENNReal.ofReal_mul hk, ENNReal.ofReal_toReal hB] at h'
  exact h'

lemma uniform_lift {A : Set (ℝ × F)} {k : ℝ≥0∞}
    (h : sampleMeasure F A ≤ k * sampleMeasure F univ) : uniform F A ≤ k := by
  change (sampleMeasure F univ)⁻¹ * sampleMeasure F A ≤ k
  calc
    _ ≤ (sampleMeasure F univ)⁻¹ * (k*sampleMeasure F univ) := by gcongr
    _ = _ := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel sample_mass_ne_zero (measure_ne_top _ _),mul_one]

theorem uniform_latitude_tail : uniform F (latitudeTail F) ≤ ENNReal.ofReal (latCoeff (Module.finrank ℝ F)) := by
  apply uniform_lift
  rw [sample_mass, sampleMeasure, Measure.restrict_apply latitudeTail_measurable, inter_comm]
  exact lift_real_bound (measure_ne_top_of_subset inter_subset_left productBody_compact.measure_lt_top.ne)
    productBody_compact.measure_lt_top.ne (latCoeff_nonneg _) (latitude_volume_bound (F := F))

noncomputable def angleCone (p : ℝ × F) : Set (ℝ × F) :=
  {q | (1/10:ℝ)*‖p.2‖*‖q.2‖ < |⟪p.2,q.2⟫_ℝ|}

lemma angleCone_measurable (p : ℝ × F) : MeasurableSet (angleCone p) :=
  measurableSet_lt ((continuous_const.mul (continuous_norm.comp continuous_snd)).measurable)
    ((continuous_const.inner continuous_snd).abs.measurable)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma normalise_unit (x : F) (hx : x ≠ 0) : ‖(‖x‖⁻¹:ℝ) • x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma angleCone_iff (p q : ℝ × F) (hp : p.2 ≠ 0) :
    q ∈ angleCone p ↔ q.2 ∈ angleBad ((‖p.2‖⁻¹:ℝ) • p.2) := by
  have hp' := norm_pos_iff.mpr hp
  change (1/10:ℝ)*‖p.2‖*‖q.2‖ < |⟪p.2,q.2⟫_ℝ| ↔
    (1/10:ℝ)*‖q.2‖ < |⟪(‖p.2‖⁻¹:ℝ) • p.2,q.2⟫_ℝ|
  rw [real_inner_smul_left,abs_mul,abs_inv,abs_of_nonneg hp'.le,← div_eq_inv_mul,lt_div_iff₀ hp']
  ring_nf

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma slice_eq_ball (z : ℝ) (hz : 0 ≤ sliceRadiusSq z) :
    Prod.mk z ⁻¹' productBody F = closedBall (0:F) (Real.sqrt (sliceRadiusSq z)) := by
  ext y
  change ‖y‖^2 ≤ sliceRadiusSq z ↔ _
  rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _),Real.sq_sqrt hz]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma empty_slice (z : ℝ) (hz : sliceRadiusSq z < 0) : Prod.mk z ⁻¹' productBody F = ∅ := by
  ext y; change ‖y‖^2 ≤ sliceRadiusSq z ↔ False
  constructor
  · intro h; linarith [sq_nonneg ‖y‖]
  · exact False.elim

/-- Exact angular slice estimate. The zero and empty slices are handled without
normalizing a zero vector or a zero-volume ball. -/
theorem angle_slice_bound (p : ℝ × F) (hp : p.2 ≠ 0) (z : ℝ) :
    volume (Prod.mk z ⁻¹' (productBody F ∩ angleCone p)) ≤
      ENNReal.ofReal (angCoeff (Module.finrank ℝ F)) * volume (Prod.mk z ⁻¹' productBody F) := by
  let e := (‖p.2‖⁻¹:ℝ) • p.2
  have he : ‖e‖ = 1 := normalise_unit _ hp
  have hcone : Prod.mk z ⁻¹' (angleCone p) = angleBad e := by
    ext y; exact angleCone_iff p (z,y) hp
  rw [preimage_inter,hcone]
  rcases lt_trichotomy (sliceRadiusSq z) 0 with hz | hz | hz
  · simp [empty_slice z hz]
  · rw [slice_eq_ball z hz.ge, hz, Real.sqrt_zero]
    have heq : closedBall (0:F) 0 ∩ angleBad e = ∅ := by
      ext y
      simp [angleBad,closedBall_zero]
    rw [heq]
    simp
  · rw [slice_eq_ball z hz.le]
    have hfin : (volume : Measure F) (closedBall 0 (Real.sqrt (sliceRadiusSq z))) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    exact lift_real_bound (measure_ne_top_of_subset inter_subset_left hfin) hfin (angCoeff_nonneg _)
      (angle_ball_bound e he _ (Real.sqrt_pos.2 hz))

/-- Integrating the angular cap bound over the actual axial coordinate. -/
theorem angle_volume_bound (p : ℝ × F) :
    volume (productBody F ∩ angleCone p) ≤ ENNReal.ofReal (angCoeff (Module.finrank ℝ F))*volume (productBody F) := by
  by_cases hp : p.2 = 0
  · have heq : angleCone p = ∅ := by ext q; simp [angleCone,hp]
    simp [heq]
  · change ((volume : Measure ℝ).prod (volume : Measure F)) (productBody F ∩ angleCone p) ≤
      _ * ((volume : Measure ℝ).prod (volume : Measure F)) (productBody F)
    rw [prod_apply (productBody_closed.measurableSet.inter (angleCone_measurable p)),
      prod_apply productBody_closed.measurableSet,← lintegral_const_mul _ (measurable_measure_prodMk_left productBody_closed.measurableSet)]
    exact lintegral_mono (angle_slice_bound p hp)

theorem uniform_angle_tail (p : ℝ × F) : uniform F (angleCone p) ≤ ENNReal.ofReal (angCoeff (Module.finrank ℝ F)) := by
  apply uniform_lift
  rw [sample_mass,sampleMeasure,Measure.restrict_apply (angleCone_measurable p),inter_comm]
  exact angle_volume_bound p

noncomputable def pairTail (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set ((ℝ × F) × (ℝ × F)) :=
  {p | p.2 ∈ angleCone p.1}

lemma pairTail_measurable : MeasurableSet (pairTail F) := by
  change MeasurableSet {p : (ℝ × F) × (ℝ × F) | (1/10:ℝ)*‖p.1.2‖*‖p.2.2‖ < |⟪p.1.2,p.2.2⟫_ℝ|}
  apply measurableSet_lt
  · exact ((continuous_const.mul (continuous_norm.comp (continuous_snd.comp continuous_fst))).mul
      (continuous_norm.comp (continuous_snd.comp continuous_snd))).measurable
  · exact (((continuous_snd.comp continuous_fst).inner (continuous_snd.comp continuous_snd)).abs).measurable

theorem uniform_pair_angle_tail : (uniform F).prod (uniform F) (pairTail F) ≤ ENNReal.ofReal (angCoeff (Module.finrank ℝ F)) := by
  rw [prod_apply pairTail_measurable]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (angCoeff (Module.finrank ℝ F)) ∂uniform F := lintegral_mono fun p => uniform_angle_tail p
    _ = _ := by simp

end KiwiLean.S0006
