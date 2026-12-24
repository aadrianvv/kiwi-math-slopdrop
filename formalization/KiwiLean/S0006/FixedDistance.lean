import KiwiLean.S0006.ShallowBody
import KiwiLean.S0006.Coordinates
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! A shallow waist has distance linear in its depth from every convex set.
A shell at positive and negative heights is thick while its translate at the
waist is absent. Three measure-preserving comparisons avoid assumptions on
the symmetry or measurability of the competitor. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped symmDiff ENNReal InnerProductSpace
set_option linter.unusedSectionVars false

noncomputable def shallowProduct (F : Type*) [NormedAddCommGroup F] (s : ℝ) : Set (ℝ × F) :=
  {p | |p.1| ≤ 1 ∧ ‖p.2‖^2 - ‖p.2‖ - s*p.1^2 ≤ 0}

noncomputable def shallowShell (F : Type*) [NormedAddCommGroup F] (s : ℝ) : Set F :=
  closedBall 0 (1+s/4) \ closedBall 0 (1+s/8)

noncomputable def shallowSlab (F : Type*) [NormedAddCommGroup F] (s : ℝ) : Set (ℝ × F) :=
  Icc (3/4:ℝ) 1 ×ˢ shallowShell F s

private lemma slab_facts {F : Type*} [NormedAddCommGroup F] {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/4) {z : ℝ} {y : F}
    (hp : (z,y) ∈ shallowSlab F s) :
    (z,y) ∈ shallowProduct F s ∧ (-z,y) ∈ shallowProduct F s ∧
      (z-(7/8:ℝ),y) ∉ shallowProduct F s := by
  obtain ⟨⟨hzl,hzu⟩,hru',hrl'⟩ := hp
  have hru : ‖y‖ ≤ 1+s/4 := by simpa [mem_closedBall,dist_zero_right] using hru'
  have hrl : 1+s/8 < ‖y‖ := by simpa [mem_closedBall,dist_zero_right,not_le] using hrl'
  have hz : (3/4:ℝ) ≤ z := hzl
  have h1 : z ≤ 1 := hzu
  have r1 : 0 ≤ ‖y‖-1 := by linarith
  have hcalc := mul_le_mul hru (show ‖y‖-1 ≤ s/4 by linarith) r1 (show (0:ℝ) ≤ 1+s/4 by linarith)
  have hz2 : (3/4:ℝ)^2 ≤ z^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/4) hz]
  have hpeak : ‖y‖^2 - ‖y‖ - s*z^2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hz2 hs.le, mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hw : (z-7/8)^2 ≤ (1/8:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h1)]
  have hwaist : 0 < ‖y‖^2-‖y‖-s*(z-7/8)^2 := by
    nlinarith [sq_nonneg (‖y‖-1), mul_le_mul_of_nonneg_left hw hs.le]
  have ha : |z| ≤ 1 := abs_le.mpr ⟨by linarith,h1⟩
  refine ⟨⟨ha,hpeak⟩,⟨by simpa only [abs_neg] using ha, by simpa only [neg_sq] using hpeak⟩,?_⟩
  exact fun hp => (not_le_of_gt hwaist) hp.2

private lemma waist_of_endpoints {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (ℝ × F)}
    (hD : Convex ℝ D) {z : ℝ} {y : F} (hz : 3/4 ≤ z)
    (hpos : (z,y) ∈ D) (hneg : (-z,y) ∈ D) : (z-7/8,y) ∈ D := by
  let b := (7/16:ℝ)/z
  have hz' : 0 < z := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbu : b ≤ 1 := (div_le_iff₀ hz').2 (by linarith)
  have h := hD hpos hneg (sub_nonneg.mpr hbu) hb (show 1-b+b=1 by ring)
  have he : (1-b) • (z,y) + b • (-z,y) = (z-7/8,y) := by
    ext
    · change (1-b)*z + b*(-z) = z-7/8
      dsimp [b]
      field_simp
      ring
    · change (1-b) • y + b • y = y
      rw [← add_smul,sub_add_cancel,one_smul]
  rwa [he] at h

private theorem powers_gap {d : ℕ} (hd : 1 ≤ d) {b a : ℝ} (hb : 1 ≤ b) (ha : b ≤ a) :
    a-b ≤ a^d-b^d := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  have hb0 : 0 ≤ b := by linarith
  have hp := pow_le_pow_left₀ hb0 ha k
  have hpa : 1 ≤ a^k := one_le_pow₀ (hb.trans ha)
  simp only [pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hpa),mul_nonneg (sub_nonneg.mpr hp) hb0]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

/-- At each height 3/4 ≤ z ≤ 1 the layer of transverse directions has
at least (s/8) times the unit ball volume. -/
theorem shallow_slab_volume {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ Module.finrank ℝ F) :
    (s/32)*(volume : Measure F).real (closedBall 0 1) ≤
      (volume : Measure (ℝ × F)).real (shallowSlab F s) := by
  have hlo : (0:ℝ) ≤ 1+s/8 := by linarith
  have hhi : (0:ℝ) ≤ 1+s/4 := by linarith
  have hab : (1+s/8:ℝ) ≤ 1+s/4 := by linarith
  have hpow := powers_gap hd (show (1:ℝ) ≤ 1+s/8 by linarith) hab
  change _ ≤ ((volume : Measure ℝ).prod (volume : Measure F)).real _
  rw [shallowSlab,measureReal_prod_prod,Real.volume_real_Icc_of_le (by norm_num : (3/4:ℝ) ≤ 1),shallowShell,
    measureReal_sdiff (closedBall_subset_closedBall hab) isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
    addHaar_real_closedBall' _ _ hlo,addHaar_real_closedBall' _ _ hhi]
  nlinarith [mul_le_mul_of_nonneg_right hpow (measureReal_nonneg (μ := (volume : Measure F)) (s := closedBall 0 1))]

/-- Three translates/reflections majorize the slab by the symmetric difference,
even when the convex competitor is not assumed measurable. -/
theorem shallow_slab_cover {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/4)
    {D : Set (ℝ × F)} (hD : Convex ℝ D) :
    volume (shallowSlab F s) ≤ volume (shallowProduct F s ∆ D) +
      volume (shallowProduct F s ∆ D) + volume (shallowProduct F s ∆ D) := by
  let M := shallowProduct F s ∆ D
  let r := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl F)
  let t := (MeasurableEquiv.addRight (-(7/8:ℝ))).prodCongr (MeasurableEquiv.refl F)
  have hr : MeasurePreserving r volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure F))
  have ht : MeasurePreserving t volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (-(7/8:ℝ))).prod (MeasurePreserving.id (volume : Measure F))
  have hcover : shallowSlab F s ⊆ (M ∪ r ⁻¹' M) ∪ t ⁻¹' M := by
    rintro ⟨z,y⟩ hp
    obtain ⟨ha,hb,hc⟩ := slab_facts hs hs1 hp
    by_cases h₁ : (z,y) ∈ D
    · by_cases h₂ : (-z,y) ∈ D
      · exact Or.inr (show (z-7/8,y) ∈ M from Or.inr ⟨waist_of_endpoints hD hp.1.1 h₁ h₂,hc⟩)
      · exact Or.inl (Or.inr (show (-z,y) ∈ M from Or.inl ⟨hb,h₂⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨ha,h₁⟩))
  calc
    volume (shallowSlab F s) ≤ volume ((M ∪ r ⁻¹' M) ∪ t ⁻¹' M) := measure_mono hcover
    _ ≤ volume (M ∪ r ⁻¹' M) + volume (t ⁻¹' M) := measure_union_le _ _
    _ ≤ (volume M + volume (r ⁻¹' M)) + volume (t ⁻¹' M) := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [hr.measure_preimage_emb r.measurableEmbedding, ht.measure_preimage_emb t.measurableEmbedding]

theorem shallow_product_distance {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/4)
    (hd : 1 ≤ Module.finrank ℝ F) {D : Set (ℝ × F)} (hD : Convex ℝ D) :
    ENNReal.ofReal ((s/96)*(volume : Measure F).real (closedBall 0 1)) ≤
      volume (shallowProduct F s ∆ D) := by
  by_cases hf : volume (shallowProduct F s ∆ D) = ⊤
  · simp [hf]
  have hc := shallow_slab_cover hs hs1 hD
  have hv := ENNReal.toReal_mono (show volume (shallowProduct F s ∆ D) + volume (shallowProduct F s ∆ D) +
    volume (shallowProduct F s ∆ D) ≠ ⊤ by finiteness) hc
  rw [ENNReal.toReal_add (by finiteness) hf,ENNReal.toReal_add hf hf] at hv
  rw [ENNReal.ofReal_le_iff_le_toReal hf]
  have h := shallow_slab_volume (F := F) hs.le hd
  simp only [measureReal_def] at h ⊢
  linarith

theorem shallow_product_mass_bound {s : ℝ} (hs1 : s ≤ 1/4) :
    (volume : Measure (ℝ × F)).real (shallowProduct F s) ≤
      (2*2^(Module.finrank ℝ F))*(volume : Measure F).real (closedBall 0 1) := by
  have H : shallowProduct F s ⊆ Icc (-(1:ℝ)) 1 ×ˢ closedBall (0:F) 2 := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    refine ⟨abs_le.mp hz,?_⟩
    have hz' : z^2 ≤ 1 := by nlinarith [sq_abs z, mul_self_le_mul_self (abs_nonneg z) hz]
    have hsq : s*z^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg z)]
    simp only [mem_closedBall,dist_zero_right]
    by_contra! h
    nlinarith [sq_nonneg (‖y‖-2)]
  have hv := measureReal_mono (μ := (volume : Measure (ℝ × F))) H
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
  rw [rectangle_volume (-1) 1 2 (by norm_num) (by norm_num)] at hv
  linarith

theorem shallow_relative_distance {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/4)
    (hd : 1 ≤ Module.finrank ℝ F) {D : Set (ℝ × F)} (hD : Convex ℝ D) :
    ENNReal.ofReal ((1/(192*2^(Module.finrank ℝ F)))*s*volume.real (shallowProduct F s)) ≤
      volume (shallowProduct F s ∆ D) := by
  apply le_trans _ (shallow_product_distance hs hs1 hd hD)
  apply ENNReal.ofReal_le_ofReal
  have hv := mul_le_mul_of_nonneg_left (shallow_product_mass_bound (F := F) hs1)
    (show (0:ℝ) ≤ (1/(192*2^(Module.finrank ℝ F)))*s by positivity)
  calc
    _ ≤ _ := hv
    _ = _ := by field_simp; ring

section Euclidean
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

theorem shallow_coord (s : ℝ) :
    (toLp 2) ⁻¹' shallowBody s (axis G) = shallowProduct G s := by
  ext p
  change (|axial (axis G) (toLp 2 p)| ≤ 1 ∧ ‖transverse (axis G) (toLp 2 p)‖^2 - ‖transverse (axis G) (toLp 2 p)‖ - s*(axial (axis G) (toLp 2 p))^2 ≤ 0) ↔ _
  rw [axial_coord,transverse_coord,WithLp.norm_toLp_snd]
  rfl

/-- Fixed-dimensional relative distance; every convex competitor is allowed,
and the volume lower bound uses the genuine Euclidean ambient space. -/
theorem ambient_shallow_distance {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/4)
    (hd : 1 ≤ Module.finrank ℝ G) {D : Set (WithLp 2 (ℝ × G))} (hD : Convex ℝ D) :
    ENNReal.ofReal ((1/(192*2^(Module.finrank ℝ G)))*s*volume.real (shallowBody s (axis G))) ≤
      volume (shallowBody s (axis G) ∆ D) := by
  let T := shallowBody s (axis G)
  have hc := shallow_coord (G := G) s
  have h₁ := (WithLp.volume_preserving_toLp ℝ G).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × G)).measurableEmbedding T
  have h₂ := (WithLp.volume_preserving_toLp ℝ G).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × G)).measurableEmbedding (T ∆ D)
  change volume ((toLp 2) ⁻¹' shallowBody s (axis G)) = _ at h₁
  rw [hc] at h₁
  rw [preimage_symmDiff] at h₂
  change volume (((toLp 2) ⁻¹' shallowBody s (axis G)) ∆ ((toLp 2) ⁻¹' D)) = _ at h₂
  rw [hc] at h₂
  have hv := shallow_relative_distance hs hs1 hd
    (hD.linear_preimage (WithLp.linearEquiv 2 ℝ (ℝ × G)).symm.toLinearMap)
  change ENNReal.ofReal ((1/(192*2^(Module.finrank ℝ G)))*s*volume.real (shallowProduct G s)) ≤
    volume (shallowProduct G s ∆ ((toLp 2) ⁻¹' D)) at hv
  simpa only [measureReal_def,h₁,h₂] using hv

variable {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace ℝ G']
    [FiniteDimensional ℝ G'] [MeasurableSpace G'] [BorelSpace G']

theorem shallow_isometry_preimage (s : ℝ) (J : G ≃ₗᵢ[ℝ] G') (e : G) :
    J ⁻¹' shallowBody s (J e) = shallowBody s e := by
  ext x
  have ha : axial (J e) (J x) = axial e x := J.inner_map_map _ _
  have ht : transverse (J e) (J x) = J (transverse e x) := by
    rw [transverse_apply,transverse_apply,ha,map_sub,map_smul]
  change (|axial (J e) (J x)| ≤ 1 ∧ ‖transverse (J e) (J x)‖^2 - ‖transverse (J e) (J x)‖ - s*(axial (J e) (J x))^2 ≤ 0) ↔ _
  rw [ha,ht,J.norm_map]
  rfl

theorem transport_shallow_distance (s k : ℝ) (J : G ≃ₗᵢ[ℝ] G') (e : G)
    (h : ∀ D : Set G, Convex ℝ D → ENNReal.ofReal (k*volume.real (shallowBody s e)) ≤
      volume (shallowBody s e ∆ D)) {D : Set G'} (hD : Convex ℝ D) :
    ENNReal.ofReal (k*volume.real (shallowBody s (J e))) ≤ volume (shallowBody s (J e) ∆ D) := by
  have h₁ := J.measurePreserving.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (shallowBody s (J e))
  have h₂ := J.measurePreserving.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (shallowBody s (J e) ∆ D)
  rw [shallow_isometry_preimage] at h₁
  rw [preimage_symmDiff,shallow_isometry_preimage] at h₂
  simpa only [measureReal_def,h₁,h₂] using h (J ⁻¹' D) (hD.linear_preimage J.toLinearEquiv.toLinearMap)

end Euclidean
end KiwiLean.S0006
#print axioms KiwiLean.S0006.ambient_shallow_distance
