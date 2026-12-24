import KiwiLean.R404.TriangularFisherWidth
import KiwiLean.R404.TriangularFisherAttachmentBound
import KiwiLean.R404.TriangularCircuitRSWInterface
import KiwiLean.R404.TriangularReservoirHighFreq

/-! R404: actual grid records inherit the moderate wired mass phase
certificate and the bounded-size high-frequency certificate. The
geometric size, central box, cutoff choices and parameter-uniform
positive contraction are all verified. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem gridInterior_nonempty {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    (m : GridMode R t) (i : Fin (gridSize m)) : ((gridContourGeometry hR m).interior i).Nonempty := by
  let C := gridPickedCandidate m i
  exact ⟨_,C.val.center_mem_inside C.property.1.1⟩

theorem gridInterior_ncard_le {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    (m : GridMode R t) (i : Fin (gridSize m)) : ((gridContourGeometry hR m).interior i).ncard ≤ (2*t+1)^2 := by
  let C := gridPickedCandidate m i
  exact (Set.ncard_le_ncard C.inside_subset_box (finite_boxAround _ _)).trans_eq (ncard_boxAround _ _)

theorem conditional_gridModerate_phaseCoupling {R t : ℕ} [Fact (0 < t)] (hR : 0 < R) (ht : 20 ≤ t)
    (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (p : Set.Icc (0 : ℝ) 1) {q : (gridExploration hR henv).Code}
    (hm : siteLaw p ((gridExploration hR henv).record q) ≠ 0)
    (i : Fin ((gridExploration hR henv).count q))
    {c K k : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hk : 0 < k)
    (hRSW : ∀ z, c ≤ (siteLaw p).real (closedCircuitRSWEvent z t))
    (harmUpper : ∀ L : ℕ, 0 < L → L ≤ 3*t →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent))
    (harmLower : k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω})
    {θ b : ℝ}
    (hθlo : b ≤ |θ| * ((coreFirstConstant k/2) * (t : ℝ)^volumeExponent))
    (hθhi : |θ| * (resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K) *
        (t : ℝ)^volumeExponent) ≤ π) :
    let X := gridExploration hR henv
    PhaseCouplingCertificate (Measure.map (X.hiddenMass q i) (siteLaw p)[|X.record q]) θ b (1/c)
      (resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2) := by
  let X := gridExploration hR henv
  dsimp only
  rw [X.conditional_wiredMassLaw p hm i]
  let j := X.activeIndex q i
  let C := gridPickedCandidate q.1 j
  let z := gridCenter t (gridPickedBox q.1 j).val
  exact (X.layoutOf q).wiredMassLaw_phaseCoupling_from_RSW_and_originArm ht z p
    C.inside_subset_box (C.inner_box_inside ht) (fun _ hx => C.boundary_lower hx)
    hc hK hk (hRSW z) harmUpper harmLower hθlo hθhi

def fisherModerateLower (k : ℝ) : ℝ := coreFirstConstant k/2

def fisherModerateUpper (K k : ℝ) : ℝ :=
  resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K)

theorem fisherModerateLower_pos {k : ℝ} (h : 0 < k) : 0 < fisherModerateLower k :=
  div_pos (coreFirstConstant_pos h) (by norm_num)

theorem fisherModerateUpper_pos {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k) : 0 < fisherModerateUpper K k := by
  have hm := coreFirstConstant_pos hk
  have hs := coreSecondConstant_pos K
  unfold fisherModerateUpper resamplingUpperConstant resamplingMeanConstant resamplingSuccess
  positivity

theorem exists_fisher_alpha {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k) :
    ∃ α > 0, α^volumeExponent ≤ π ∧ fisherModerateUpper K k * α^volumeExponent ≤ π ∧
      fisherModerateLower k * (α/2)^volumeExponent ≤ π := by
  let B := fisherModerateUpper K k
  let b := fisherModerateLower k
  let Z := 1+B+b
  have hB : 0 < B := fisherModerateUpper_pos hK hk
  have hb : 0 < b := fisherModerateLower_pos hk
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let α := (π/Z) ^ (1 / volumeExponent)
  have hα : 0 < α := by dsimp [α]; positivity
  have hp : α^volumeExponent = π/Z := by
    unfold α
    rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ volumeExponent_pos.ne',Real.rpow_one]
  have hB' : B * (π/Z) ≤ π := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hZ).mpr
    dsimp [Z]
    nlinarith [Real.pi_pos]
  have hb' : b * (π/Z) ≤ π := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hZ).mpr
    dsimp [Z]
    nlinarith [Real.pi_pos]
  refine ⟨α,hα,?_,by rwa [hp],?_⟩
  · rw [hp]
    exact div_le_self Real.pi_pos.le (by dsimp [Z]; linarith)
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) volumeExponent_pos.le)
      hb.le).trans (hp.symm ▸ hb')

/-- A positive phase-gap rate valid simultaneously in the floor-scale
moderate branch and the fixed-scale high branch of FISHER. The rate
depends on the named constants, not the record or outer radius. -/
theorem exists_uniform_grid_phase_gap {K k c ε α : ℝ} {t₀ : ℕ}
    (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) (hε : 0 < ε) (hα : 0 < α)
    (ht₀ : 20 ≤ t₀) (hαπ : α^volumeExponent ≤ π)
    (hαhi : fisherModerateUpper K k * α^volumeExponent ≤ π)
    (hαlo : fisherModerateLower k * (α/2)^volumeExponent ≤ π) :
    ∃ κ > 0, ∀ {θ : ℝ}, θ ≠ 0 → |θ| ≤ π →
      let t := fisherWidth α t₀ θ
      ∀ [Fact (0 < t)] {R : ℕ} (hR : 0 < R)
        (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
        (p : Set.Icc (0 : ℝ) 1), ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
        (∀ z, c ≤ (siteLaw p).real (closedCircuitRSWEvent z t)) →
        (∀ L : ℕ, 0 < L → L ≤ 3*t →
          (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) →
        k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
          (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} →
        let X := gridExploration hR henv
        ∀ q : X.Code, siteLaw p (X.record q) ≠ 0 → ∀ i : Fin (X.count q),
          ‖∫ ω, latticePhase θ (X.hiddenMass q i ω) ∂(siteLaw p)[|X.record q]‖ ≤ Real.exp (-κ) := by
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
  intro θ hθ hθπ t inst R hR henv p hp hp' hRSW harmUpper harmLower X q hm i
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
    have h := hGap₁ (conditional_gridModerate_phaseCoupling hR ht henv p hm i hc hK hk hRSW
      harmUpper harmLower hlo hhi)
    rw [integral_map (X.measurable_hiddenMass q i).aemeasurable
      (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at h
    exact h.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
  · have ht : t = t₀ := by change fisherWidth α t₀ θ = t₀; rw [fisherWidth,ite_eq_right hSmall]
    obtain ⟨z,hz⟩ := gridInterior_nonempty hR q.1 (X.activeIndex q i)
    have hN : ((X.layoutOf q).interior (X.activeIndex q i)).ncard ≤ N := by
      change ((gridContourGeometry hR q.1).interior (X.activeIndex q i)).ncard ≤ (2*t₀+1)^2
      simpa only [ht] using gridInterior_ncard_le hR q.1 (X.activeIndex q i)
    have h := hGap₂ (X.conditional_high_frequency_coupling p hm i hz hN hε.le hp hp' (le_of_not_ge hSmall) hθπ)
    rw [integral_map (X.measurable_hiddenMass q i).aemeasurable
      (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at h
    exact h.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))

#print axioms conditional_gridModerate_phaseCoupling
#print axioms exists_fisher_alpha
#print axioms exists_uniform_grid_phase_gap

end KiwiLean.R404.Triangular
