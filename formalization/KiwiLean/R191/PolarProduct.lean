import KiwiLean.R191.PolarFrame
import KiwiLean.R192.CoordinateBallVolume

/-! # R191 §2: the volume inequality for the one-sided polar

At `p = 1` the R192 coordinate-ball calculation gives the exact volume
of the cross-polytope. The simplex occupies at least a `2⁻ᵈ` fraction:
its sign images cover the cross-polytope. Only the inequality is needed,
so there is no need to identify the overlaps of the orthants.
-/
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace KiwiLean.R191

open R192.CoordinateBallVolume

variable {d : ℕ}

theorem volume_crossPolytope (d : ℕ) :
    volume (crossPolytope d) = 2 ^ d * (d.factorial : ℝ≥0∞)⁻¹ := by
  have he : crossPolytope d = {x : Ambient d | coordinateGauge 1 x.ofLp ≤ 1} := by
    ext x
    simp [coordinateGauge, crossPolytope]
  have hg : Real.Gamma (1 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have hd : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  rw [he, volume_euclidean_closed (by norm_num : (0 : ℝ) < 1), ballVolumeFormula,
    div_one, hg, mul_one, div_one, add_comm, Real.Gamma_nat_eq_factorial,
    ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv]

private def flipCoordinate (s : Bool) (x : ℝ) : ℝ := if s then x else -x

private theorem flip_volume (s : Bool) : MeasurePreserving (flipCoordinate s) := by
  cases s
  · exact Measure.measurePreserving_neg _
  · exact MeasurePreserving.id _

private def flipOrthant (σ : Fin d → Bool) (x : Ambient d) : Ambient d :=
  WithLp.toLp 2 (fun i => flipCoordinate (σ i) (x i))

private theorem flipOrthant_volume (σ : Fin d → Bool) : MeasurePreserving (flipOrthant σ) :=
  (PiLp.volume_preserving_toLp (Fin d)).comp
    ((volume_preserving_pi (α' := fun _ : Fin d => ℝ) (β' := fun _ => ℝ)
      (f := fun i => flipCoordinate (σ i)) (fun i => flip_volume (σ i))).comp
        (PiLp.volume_preserving_ofLp (Fin d)))

private theorem measurable_orthantSimplex (d : ℕ) : MeasurableSet (orthantSimplex d) := by
  have hp : MeasurableSet {u : Fin d → ℝ | ∀ i, 0 ≤ u i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hs : MeasurableSet {u : Fin d → ℝ | ∑ i, u i ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  exact (hp.inter hs).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem cross_cover (d : ℕ) :
    crossPolytope d ⊆ ⋃ σ : Fin d → Bool, flipOrthant σ ⁻¹' orthantSimplex d := by
  intro u hu
  let σ : Fin d → Bool := fun i => decide (0 ≤ u i)
  have he (i : Fin d) : (flipOrthant σ u) i = |u i| := by
    change flipCoordinate (σ i) (u i) = _
    by_cases h : 0 ≤ u i
    · simp [σ, flipCoordinate, h, abs_of_nonneg h]
    · simp [σ, flipCoordinate, h, abs_of_neg (not_le.mp h)]
  refine mem_iUnion.mpr ⟨σ, ?_⟩
  change (∀ i, 0 ≤ (flipOrthant σ u) i) ∧ ∑ i, (flipOrthant σ u) i ≤ 1
  simp only [he]
  exact ⟨fun _ => abs_nonneg _, hu⟩

theorem simplex_volume_lower (d : ℕ) :
    (d.factorial : ℝ≥0∞)⁻¹ ≤ volume (orthantSimplex d) := by
  have h : volume (crossPolytope d) ≤ 2 ^ d * volume (orthantSimplex d) := by
    refine (measure_mono (cross_cover d)).trans ((measure_iUnion_fintype_le _ _).trans_eq ?_)
    have hv (σ : Fin d → Bool) : volume (flipOrthant σ ⁻¹' orthantSimplex d) =
        volume (orthantSimplex d) :=
      (flipOrthant_volume σ).measure_preimage (measurable_orthantSimplex d).nullMeasurableSet
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [volume_crossPolytope] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by finiteness)).mp h

/-- The polar volume product in (5), with no choice of normalization
or determinant hypothesis left over. -/
theorem polar_macbeath_product {D : Set (Ambient d)} (hD : IsCompact D) (hc : Convex ℝ D)
    (h0 : (0 : Ambient d) ∈ interior D) :
    (d.factorial : ℝ≥0∞)⁻¹ * (2 ^ d * (d.factorial : ℝ≥0∞)⁻¹) ≤
      volume (polar D) * volume (macbeath D 0) := by
  obtain ⟨b, hb, hbound⟩ := maximal_polar_frame hD h0
  calc
    _ ≤ volume (orthantSimplex d) * volume (crossPolytope d) := by
      rw [volume_crossPolytope]
      exact mul_le_mul_left (simplex_volume_lower d) _
    _ = _ := (volume_dual_images (frameMap b) (orthantSimplex d) (crossPolytope d)).symm
    _ ≤ _ := mul_le_mul' (measure_mono (simplex_image_subset b hb))
      (measure_mono (cross_preimage_subset hD.isClosed hc (interior_subset h0) b hbound))

end KiwiLean.R191
end
