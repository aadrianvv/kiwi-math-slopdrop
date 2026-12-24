import KiwiLean.P5e.SpectralGlobal

/-! Recover the unnormalized surface mean from the probability-sphere mean. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Real Mellin
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} {r : ℝ} {H : E → ℝ}

theorem BallMode.surface_mean (h : BallMode K r H) (hk : Squash.Pointed K)
    (c : ℝ) (z : E) {t : ℝ} (ht : 0 < t) (hb : closedBall z t ⊆ Kᶜ) :
    (∫ u : Surface E, (c * coneProfile H r (z+t • u.val) - c * coneProfile H r z)
      ∂(volume : Measure E).toSphere) = 0 := by
  let F := coneProfile H r
  have hc : Continuous F := h.profile_continuous
  let V := (volume : Measure (E)).toSphere
  let I : Surface (E) → ℝ := fun u ↦ F (z+t • u.val)
  have hcc : Continuous I := by unfold I; fun_prop
  let _ : CompactSpace (Surface (E)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hI : Integrable I V := hcc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ u, I u ∂angle (E)) = F z := h.profile_spherical hk z ht hb
  have hm : V univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hn' : V univ ≠ ∞ := measure_ne_top _ _
  have hs : ((V univ)⁻¹).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨ENNReal.inv_ne_zero.mpr hn', ENNReal.inv_ne_top.mpr hm⟩
  have hp : ((V univ)⁻¹).toReal * (V univ).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.inv_mul_cancel hm hn',ENNReal.toReal_one]
  change (∫ u, I u ∂((V univ)⁻¹ • V)) = F z at he
  rw [integral_smul_measure,smul_eq_mul] at he
  have hI' : (∫ u, I u ∂V) = F z * (V univ).toReal := by
    apply mul_left_cancel₀ hs
    rw [he, ← mul_left_comm, hp, mul_one]
  change (∫ u : Surface (E), c * I u - c * F z ∂V) = 0
  rw [integral_sub (hI.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, hI']
  unfold Measure.real
  ring

#print axioms BallMode.surface_mean
end
end KiwiLean.P5e.Cone.Caps
