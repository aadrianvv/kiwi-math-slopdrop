import KiwiLean.Nill.Wave1_1BasisCount
import KiwiLean.Nill.Wave1_1CountError

open MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise
namespace KiwiLean.Wave1_1

/-- Relative lattice-point counting error of a well-rounded convex body,
with respect to an actual affine lattice in the chosen chart. -/
theorem basis_relative_count
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [LinearOrder I] [WellFoundedLT I]
    (b : Module.Basis I ℝ E)
    (p : E) (K : Set E) (counted : Finset (Submodule.span ℤ (Set.range b)).toAddSubgroup)
    (R w r δ : ℝ) (hR : 0 < R) (hw : 0 < w) (hr : 0 < r)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hK : Convex ℝ K) (hcounted : ∀ i, i ∈ counted ↔ (i : E) - p ∈ K)
    (hout : ∀ x ∈ K, ‖x‖ ≤ R) (hin : ∀ v : E, ‖v‖ ≤ r → v ∈ K)
    (hwidth : ∀ u ∈ integerDual (Submodule.span ℤ (Set.range b)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ K, ∃ z ∈ K, w ≤ ⟪u, y - z⟫_ℝ)
    (hδbound : Real.sqrt (coverConstantSq (Module.finrank ℝ E)) * (2 * R) / w ≤ δ * r) :
    |(counted.card : ℝ) / (volume.real K / volume.real (ZSpan.fundamentalDomain b)) - 1| ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * δ := by
  let q : ℝ≥0∞ := volume (ZSpan.fundamentalDomain b)
  have hq0 : q ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have hqtop : q ≠ ⊤ :=
    ne_top_of_le_ne_top b.parallelepiped.isCompact.measure_ne_top
      (measure_mono (ZSpan.fundamentalDomain_subset_parallelepiped b))
  have hk0 : 0 < volume K := by
    apply (Metric.measure_ball_pos volume (0 : E) hr).trans_le (measure_mono ?_)
    intro y hy
    exact hin _ (by simpa using (Metric.mem_ball.mp hy).le)
  have hkt : volume K ≠ ⊤ := by
    apply ne_top_of_le_ne_top ((isCompact_closedBall (0 : E) R).measure_ne_top (μ := volume))
    apply measure_mono
    intro y hy
    apply Metric.mem_closedBall.mpr
    simpa using hout y hy
  have hV : 0 < volume.real K / q.toReal :=
    div_pos (ENNReal.toReal_pos hk0.ne' hkt) (ENNReal.toReal_pos hq0 hqtop)
  have hs (t : ℝ) (ht : 0 ≤ t) :
      (q⁻¹ * volume (t • K)).toReal =
        t ^ (Module.finrank ℝ E) * (volume.real K / q.toReal) := by
    rw [Measure.addHaar_smul_of_nonneg _ ht, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _), Measure.real, div_eq_mul_inv]
    ring
  have hst (t : ℝ) (ht : 0 ≤ t) : q⁻¹ * volume (t • K) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg _ ht]
    exact ENNReal.mul_ne_top (by simp [hq0]) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkt)
  obtain ⟨hl, hu⟩ := basis_lattice_width_count b p K counted R w r δ hR hw hδ hδ₁
    hK hcounted hout hin hwidth hδbound
  have hlo := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hl
  have hhi := ENNReal.toReal_mono (hst (1+δ) (by linarith)) hu
  rw [hs _ (sub_nonneg.mpr hδ₁), ENNReal.toReal_natCast] at hlo
  rw [hs _ (by linarith), ENNReal.toReal_natCast] at hhi
  exact relative_error_of_dilation_bounds _ δ _ hδ.le hδ₁
    ((le_div_iff₀ hV).mpr hlo) ((div_le_iff₀ hV).mpr hhi)

#print axioms basis_relative_count
end KiwiLean.Wave1_1

