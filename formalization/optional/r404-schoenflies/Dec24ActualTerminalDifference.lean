import KiwiLean.R404.Dec24ActualTerminalFisher

/-! Native terminal-shell bound for every fixed lattice difference, from
the actual Bernoulli exterior records and only the stated ordinary
percolation and planar inputs. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem exists_actual_triangular_terminal_diff_from_published {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ (j n : ℕ), let r := ((4*s : ℕ) : ℝ)
      |diff j (lastShellMass p r) n| ≤
        fourierConstant volumeExponent γ j * E * r ^ (-(armExponent + volumeExponent * (1+j))) := by
  obtain ⟨E,hE,γ,hγ,hEnv⟩ := exists_actual_triangular_terminalFourier_FISHER3 ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  refine ⟨E,hE,γ,hγ,?_⟩
  intro s hs sides p hp hp' H j n r
  have hr : 0 < r := by change (0:ℝ) < ((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have hshell := terminalShell_measurable measurable_clusterRadius r
  let P := lastShellMass p r
  have sum : Summable P := measuredShellMass_summable hshell measurable_clusterVolume
  have absSum : Summable (fun l => |P l|) := by
    have hn (l : ℕ) : 0 ≤ P l := measuredShellMass_nonneg (siteLaw p) _ _ l
    simpa only [abs_of_nonneg (hn _)] using sum
  have env := hEnv hs sides p hp hp' H
  have bound := diff_le_of_shellFourier absSum (mul_nonneg hE (by positivity)) hγ hr volumeExponent_pos env j n
  have power : -armExponent - volumeExponent*((j+1:ℕ):ℝ) = -(armExponent+volumeExponent*(1+j)) := by push_cast; ring
  rwa [← mul_assoc, mul_div_assoc, ← Real.rpow_natCast (r ^ volumeExponent), ← Real.rpow_mul hr.le,
    ← Real.rpow_sub hr, power] at bound

#print axioms exists_actual_triangular_terminal_diff_from_published
end KiwiLean.R404.Triangular
end
