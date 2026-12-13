import KiwiLean.P9a.AxisStretch

/-! Exact volumes of the local counting ellipsoids. -/
namespace KiwiLean.P9a.Geometry
open Module MeasureTheory Metric Set
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : E}

private theorem det_swap (P : E →ₗ[ℝ] ℝ) (Q : ℝ →ₗ[ℝ] E) :
    LinearMap.det (1 + Q.comp P) = LinearMap.det (1 + P.comp Q) := by
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ ℝ
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp b c b,
    LinearMap.toMatrix_comp c b c, Matrix.det_one_add_mul_comm]

theorem det_stretch (hn : ‖n‖ = 1) (a : ℝ) : LinearMap.det (stretch n a) = a := by
  let Q : ℝ →ₗ[ℝ] E := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ((a-1) • n)
  have he : 1 + (innerₗ E n).comp Q = a • (1 : ℝ →ₗ[ℝ] ℝ) := by
    ext
    simp only [Q, LinearMap.add_apply, Module.End.one_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, LinearMap.id_apply, innerₗ_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, LinearMap.smul_apply, smul_eq_mul]
    ring
  change LinearMap.det (1 + Q.comp (innerₗ E n)) = a
  rw [det_swap, he, LinearMap.det_smul, Module.finrank_self, pow_one, map_one, mul_one]

def oval (n : E) (a : ℝ) (p : E) (t : ℝ) :=
  (fun x ↦ p+x) '' (stretch n a '' closedBall 0 t)

omit [FiniteDimensional ℝ E] in
theorem mem_oval {a t : ℝ} {p x : E} :
    x ∈ oval n a p t ↔ ∃ z, ‖z‖ ≤ t ∧ p + stretch n a z = x := by
  unfold oval
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, by simpa [mem_closedBall] using hz, rfl⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨_, ⟨z, by simpa [mem_closedBall] using hz, rfl⟩, rfl⟩

theorem oval_compact (n : E) (a : ℝ) (p : E) (t : ℝ) : IsCompact (oval n a p t) :=
  ((isCompact_closedBall _ _).image (stretch n a).continuous_of_finiteDimensional).image
    (continuous_const.add continuous_id)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem oval_volume (hn : ‖n‖ = 1) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (p : E) :
    μ.real (oval n a p t) =
      a * (t ^ finrank ℝ E * μ.real (closedBall 0 1)) := by
  rw [oval, measureReal_def, image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, det_stretch hn, abs_of_nonneg ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ← measureReal_def,
    Measure.addHaar_real_closedBall' μ 0 ht]

#print axioms det_stretch
#print axioms oval_volume
end
end KiwiLean.P9a.Geometry
