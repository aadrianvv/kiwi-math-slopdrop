import KiwiLean.Nill.Wave1_1Transference

open scoped InnerProductSpace
namespace KiwiLean.Wave1_1

/-- Lattice width gives an inverse-width Euclidean covering radius when the
body is enclosed in a ball of fixed radius. -/
theorem covering_by_lattice_width
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : AddSubgroup E) (K : Set E) (R w : ℝ) (hR : 0 < R) (hw : 0 < w)
    (hL : Submodule.span ℝ (L : Set E) = ⊤)
    (hD : Submodule.span ℝ (integerDual L : Set E) = ⊤)
    (hball : ∀ x ∈ K, ‖x‖ ≤ R)
    (hwidth : ∀ u ∈ integerDual L, u ≠ 0 →
      ∃ y ∈ K, ∃ z ∈ K, w ≤ ⟪u, y - z⟫_ℝ) :
    ∀ x : E, ∃ z ∈ L, dist x z ≤
        Real.sqrt (coverConstantSq (Module.finrank ℝ E)) * (2 * R) / w := by
  have hb : 0 < w / (2 * R) := by positivity
  have hnorm (u : E) (hu : u ∈ integerDual L) (hu0 : u ≠ 0) :
      (w / (2 * R)) ^ 2 ≤ ‖u‖ ^ 2 := by
    obtain ⟨y, hy, z, hz, hs⟩ := hwidth u hu hu0
    have hd : ‖y - z‖ ≤ 2 * R := by
      calc
        ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith [hball y hy, hball z hz]
    have h : w ≤ ‖u‖ * (2 * R) :=
      hs.trans ((le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))
    exact pow_le_pow_left₀ hb.le ((div_le_iff₀ (by positivity)).mpr h) _
  intro x
  obtain ⟨z, hz, hdist⟩ := covering_by_dual_minimum
    (Module.finrank ℝ E) E rfl L hL hD _ (by positivity) hnorm x
  refine ⟨z, hz, ?_⟩
  rw [dist_eq_norm]
  have hs : (Real.sqrt (coverConstantSq (Module.finrank ℝ E))) ^ 2 =
      coverConstantSq (Module.finrank ℝ E) := Real.sq_sqrt (coverConstantSq_nonneg _)
  have he : (Real.sqrt (coverConstantSq (Module.finrank ℝ E)) * (2 * R) / w) ^ 2 =
      coverConstantSq (Module.finrank ℝ E) / (w / (2 * R)) ^ 2 := by
    rw [div_pow, mul_pow, hs, div_pow]
    field_simp [hR.ne', hw.ne']
  have hpos : 0 ≤ Real.sqrt (coverConstantSq (Module.finrank ℝ E)) * (2 * R) / w := by positivity
  rw [← he] at hdist
  nlinarith [norm_nonneg (x - z)]

#print axioms covering_by_lattice_width
end KiwiLean.Wave1_1

