import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R404.TriangularActualShellEq9

/-! R404 application of the shared native outer face theorem.
Only the supplied outer-face premise is removed here. The checked
R404 theorem still has its own explicitly stated percolation and
strict crosscut side inputs. -/

namespace KiwiLean.R404.Triangular

open Set MeasureTheory Filter
open scoped ENNReal Classical Real BigOperators
noncomputable section

open RectangleCrossing

theorem exists_actual_triangular_shell_eq9_with_outer_face {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K kArm cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hkArm : 0 < kArm) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K kArm cShield c₀ c₁ c₂ c₃ →
      ∀ (j k n : ℕ) (D : ℝ), 0 < k → 0 < n → 0 ≤ D → D * ((j+2 : ℕ) : ℝ) ≤ k →
      let r := ((4*s : ℕ) : ℝ)
      |diff j (shellMass p r) n| ≤ shellConstant j
        (fourierConstant volumeExponent γ j * E) (fourierConstant volumeExponent γ (j+1) * E)
        (localShellMomentConstant K k) *
        r^(-(armExponent + volumeExponent*(1+j))) *
        min 1 ((r^volumeExponent / (n : ℝ))^D) :=
  exists_actual_triangular_shell_eq9_from_published ht₀ hK hkArm hShield hε hc₀ hc₀₁ h₁ h₂ h₃
    simpleOuterFaceBoundary

end
end KiwiLean.R404.Triangular
