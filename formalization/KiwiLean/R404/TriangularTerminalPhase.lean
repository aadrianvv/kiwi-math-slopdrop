import KiwiLean.R404.TriangularFisherGridPhase

/-! R404 §5: phase suppression is a property of the original Bernoulli
wired law of a picked circuit. As terminal exterior conditioning preserves
that law, no finite-radius cutoff or exterior-record length enters. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem exists_uniform_grid_wired_phase_gap {K k c ε α : ℝ} {t₀ : ℕ}
    (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) (hε : 0 < ε) (hα : 0 < α)
    (ht₀ : 20 ≤ t₀) (hαπ : α^volumeExponent ≤ π)
    (hαhi : fisherModerateUpper K k * α^volumeExponent ≤ π)
    (hαlo : fisherModerateLower k * (α/2)^volumeExponent ≤ π) :
    ∃ κ > 0, ∀ {θ : ℝ}, θ ≠ 0 → |θ| ≤ π →
      let t := fisherWidth α t₀ θ
      ∀ [Fact (0 < t)] {R : ℕ} (hR : 0 < R)
        (p : Set.Icc (0 : ℝ) 1), ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
        (∀ z, c ≤ (siteLaw p).real (closedCircuitRSWEvent z t)) →
        (∀ L : ℕ, 0 < L → L ≤ 3*t →
          (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) →
        k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
          (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} →
        ∀ (m : GridMode R t) (i : Fin (gridSize m)),
          ‖∫ n, latticePhase θ n ∂(gridContourGeometry hR m).wiredMassLaw i p‖ ≤ Real.exp (-κ) := by
  let b := fisherModerateLower k * (α/2)^volumeExponent
  let δ := resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2
  let w := fisherFrequencyCutoff α t₀
  let N := (2*t₀+1)^2
  have hb : 0 < b := mul_pos (fisherModerateLower_pos hk) (by positivity)
  have hw : 0 < w := fisherFrequencyCutoff_pos hα (by omega)
  have hwπ : w ≤ π := fisherFrequencyCutoff_le_pi hα (by omega) hαπ
  have hδ : 0 < δ := by
    have hm := coreFirstConstant_pos hk
    have hs := coreSecondConstant_pos K
    unfold δ resamplingSuccess
    positivity
  obtain ⟨κ₁,hκ₁,hGap₁⟩ := uniform_measure_phase_gap_of_certificates hb hαlo (by positivity : 0 ≤ 1/c) hδ
  obtain ⟨κ₂,hκ₂,hGap₂⟩ := uniform_measure_phase_gap_of_certificates hw hwπ
    (zero_le_one : (0 : ℝ) ≤ 1) (pow_pos (pow_pos hε N) 2)
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,?_⟩
  intro θ hθ hθπ t inst R hR p hp hp' hRSW harmUpper harmLower m i
  let G := gridContourGeometry hR m
  let C := gridPickedCandidate m i
  let z := gridCenter t (gridPickedBox m i).val
  by_cases hSmall : |θ| ≤ w
  · have hWin := fisherWidth_moderate_window hθ hα (by omega : 0 < t₀) hSmall
    have ht : 20 ≤ t := ht₀.trans (fisherWidth_ge_base hθ hα (by omega))
    have hlo : b ≤ |θ| * ((coreFirstConstant k/2) * (t : ℝ)^volumeExponent) := by
      unfold b
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hWin.1 (fisherModerateLower_pos hk).le
    have hhi : |θ| * (fisherModerateUpper K k * (t : ℝ)^volumeExponent) ≤ π := by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hWin.2 (fisherModerateUpper_pos hK hk).le).trans hαhi
    have H := G.wiredMassLaw_phaseCoupling_from_RSW_and_originArm ht z p
      C.inside_subset_box (C.inner_box_inside ht) (fun _ hx => C.boundary_lower hx)
      hc hK hk (hRSW z) harmUpper harmLower hlo hhi
    exact (hGap₁ H).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
  · have ht : t = t₀ := by change fisherWidth α t₀ θ = t₀; rw [fisherWidth,ite_eq_right hSmall]
    obtain ⟨x,hx⟩ := gridInterior_nonempty hR m i
    have hN : (G.interior i).ncard ≤ N := by
      simpa only [ht] using gridInterior_ncard_le hR m i
    have H := G.wiredMassLaw_phaseCoupling ((finite_boxAround z t).subset C.inside_subset_box)
      hx hN p hε.le hp hp' (le_of_not_ge hSmall) hθπ
    exact (hGap₂ H).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))

#print axioms exists_uniform_grid_wired_phase_gap

end KiwiLean.R404.Triangular
