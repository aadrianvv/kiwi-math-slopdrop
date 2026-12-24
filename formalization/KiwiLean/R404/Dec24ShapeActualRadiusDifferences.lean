import KiwiLean.R404.Dec24ShapeActualRadiusEnvelope
import KiwiLean.R404.Dec24ShapeConditionedRadius

/-! K1613, §4: every finite difference of the original radius-restricted mass law at any larger integer threshold, at the uniform cost of the same base scale. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem lastShell_eq_exactRadiusMass (p : Set.Icc (0:ℝ) 1) (J : ℕ) :
    lastShellMass p (J:ℝ) = exactRadiusMass p (J:ℝ≥0∞) := by
  funext n
  unfold lastShellMass terminalShellMass measuredShellMass exactRadiusMass
  congr 1
  ext ω
  constructor
  · intro h
    exact ⟨h.2,by simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_natCast] using h.1.1⟩
  · intro h
    exact ⟨⟨by simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_natCast] using h.2,
      (finite_radius_iff_finite_volume ω).mpr (h.1.symm ▸ ENat.natCast_ne_top n)⟩,h.1⟩

theorem exists_actual_all_radius_differences {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ J : ℕ, 4*s ≤ J → ∀ (j n : ℕ), let r := ((4*s : ℕ) : ℝ)
      |diff j (exactRadiusMass p (J:ℝ≥0∞)) n| ≤
        fourierConstant volumeExponent γ j * E * r ^ (-(armExponent + volumeExponent * (1+j))) := by
  obtain ⟨E,hE,γ,hγ,hEnv⟩ := exists_terminalFourier_all_larger_radii ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  refine ⟨E,hE,γ,hγ,?_⟩
  intro s hs sides p hp hp' H J jr j n r
  have hr : 0 < r := by change (0:ℝ) < ((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have hshell := terminalShell_measurable measurable_clusterRadius (J:ℝ)
  let P := lastShellMass p (J:ℝ)
  have sum : Summable P := measuredShellMass_summable hshell measurable_clusterVolume
  have absSum : Summable (fun l => |P l|) := by
    have hn (l : ℕ) : 0 ≤ P l := measuredShellMass_nonneg (siteLaw p) _ _ l
    simpa only [abs_of_nonneg (hn _)] using sum
  have env := hEnv hs sides p hp hp' H J jr
  have bound := diff_le_of_shellFourier absSum (mul_nonneg hE (by positivity)) hγ hr volumeExponent_pos env j n
  have power : -armExponent - volumeExponent*((j+1:ℕ):ℝ) = -(armExponent+volumeExponent*(1+j)) := by push_cast; ring
  rw [← lastShell_eq_exactRadiusMass]
  rwa [← mul_assoc, mul_div_assoc, ← Real.rpow_natCast (r ^ volumeExponent), ← Real.rpow_mul hr.le,
    ← Real.rpow_sub hr, power] at bound

#print axioms exists_actual_all_radius_differences
end KiwiLean.R404.Triangular
end

