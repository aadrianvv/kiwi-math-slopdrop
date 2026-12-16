import KiwiLean.R404.TriangularFisherActualEnvelope
import KiwiLean.R404.TriangularVolumeMomentScale

/-! R404: PROOF §5 (9) for the actual triangular shell, using the
proved FISHER (3) and VOLUME (2) rather than assuming either
the Fourier envelope or a truncated volume moment. The only
inputs are the explicitly named percolation and planar facts. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

open RectangleCrossing

def localShellMomentConstant (K : ℝ) (k : ℕ) : ℝ :=
  (latticeVolumeMomentConstant K * (2 : ℝ)^volumeExponent)^k * (k.factorial : ℝ)

theorem localShellMomentConstant_nonneg (K : ℝ) (k : ℕ) : 0 ≤ localShellMomentConstant K k := by
  have h := latticeVolumeMomentConstant_pos K
  unfold localShellMomentConstant
  positivity

theorem exists_actual_triangular_shell_eq9_from_published {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K kArm cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hkArm : 0 < kArm) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K kArm cShield c₀ c₁ c₂ c₃ →
      ∀ (j k n : ℕ) (D : ℝ), 0 < k → 0 < n → 0 ≤ D → D * ((j+2 : ℕ) : ℝ) ≤ k →
      let r := ((4*s : ℕ) : ℝ)
      |diff j (shellMass p r) n| ≤ shellConstant j
        (fourierConstant volumeExponent γ j * E) (fourierConstant volumeExponent γ (j+1) * E)
        (localShellMomentConstant K k) *
        r^(-(armExponent + volumeExponent*(1+j))) *
        min 1 ((r^volumeExponent / (n : ℝ))^D) := by
  obtain ⟨E,hE,γ,hγ,hEnv⟩ :=
    exists_actual_triangular_shellFourier_FISHER3 ht₀ hK hkArm hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  refine ⟨E,hE,γ,hγ,?_⟩
  intro s hs hSides p hp hp' H j k n D hk₀ hn hD hk r
  have hr : 1 ≤ r := by change (1 : ℝ) ≤ ((4*s : ℕ) : ℝ); exact_mod_cast (show 1 ≤ 4*s by omega)
  have hr' : 0 < r := by linarith
  have hMomRaw := integral_truncatedVolume_pow_le_Volume2_raw hr (by norm_num : (1 : ℝ) ≤ 2)
    hk₀ p hK (fun L hL hL' => H.arm_upper L hL (by
      have hR : (2*r)/2 = r := by ring
      rw [hR] at hL'
      change (L : ℝ) ≤ ((4*s : ℕ) : ℝ) at hL'
      exact_mod_cast hL'))
  have he : r^(volumeExponent*(k : ℝ)-armExponent) =
      r^(-armExponent) * (r^volumeExponent)^k := by
    rw [← Real.rpow_natCast (r^volumeExponent) k,← Real.rpow_mul hr'.le,← Real.rpow_add hr']
    congr 1
    ring
  have hMom : (∫ ω, truncatedVolume (2*r) ω ^ k ∂siteLaw p) ≤
      localShellMomentConstant K k * r^(-armExponent) * (r^volumeExponent)^k := by
    rw [he,← mul_assoc] at hMomRaw
    exact hMomRaw
  refine radialShell_eq9 measurable_clusterRadius measurable_clusterVolume j k n hr' hγ volumeExponent_pos hn
    hE (localShellMomentConstant_nonneg K k) hD hk ?_
    (truncatedVolume_nonneg (2*r)) (fun ω hw => (truncatedVolume_eq_on_shell hr'.le hw.1).le)
    (integrable_truncatedVolume_pow (2*r) k (siteLaw p)) hMom
  intro θ hθ
  rw [← measuredShellCharacteristic_eq (radialShell_measurable measurable_clusterRadius r)
    measurable_clusterVolume θ]
  exact hEnv hs hSides p hp hp' H θ hθ

#print axioms exists_actual_triangular_shell_eq9_from_published

end KiwiLean.R404.Triangular
