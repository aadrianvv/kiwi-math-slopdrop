import KiwiLean.R398.CrosscutSeparation
import KiwiLean.R398.OuterFaceR404Bridge

/-! Exact two-sided topology for the strict triangular slab
crosscut, and the actual R404 shell estimate with both of its
previous planar inputs discharged. -/

namespace KiwiLean.R404.Triangular

open Set MeasureTheory Filter
open scoped ENNReal Classical Real BigOperators
noncomputable section

open RectangleCrossing

/-- Each literal simple strict crosscut has distinct upper and
lower slab components, both approaching its whole trace. -/
theorem crosscutTwoSides {s : ℕ} (hs : 0 < s) : CrosscutTwoSides s := by
  intro r
  exact ⟨(r.trace_subset_both_closures hs).1,
    (r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩

theorem crosscutTraceAccessible {s : ℕ} (hs : 0 < s) : CrosscutTraceAccessible s :=
  (crosscutTwoSides hs).accessible

theorem exists_actual_triangular_shell_eq9_with_planar_proofs {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K kArm cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hkArm : 0 < kArm) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K kArm cShield c₀ c₁ c₂ c₃ →
      ∀ (j k n : ℕ) (D : ℝ), 0 < k → 0 < n → 0 ≤ D → D * ((j+2 : ℕ) : ℝ) ≤ k →
      let r := ((4*s : ℕ) : ℝ)
      |diff j (shellMass p r) n| ≤ shellConstant j
        (fourierConstant volumeExponent γ j * E) (fourierConstant volumeExponent γ (j+1) * E)
        (localShellMomentConstant K k) *
        r^(-(armExponent + volumeExponent*(1+j))) *
        min 1 ((r^volumeExponent / (n : ℝ))^D) := by
  obtain ⟨E,hE,γ,hγ,eq9⟩ := exists_actual_triangular_shell_eq9_with_outer_face ht₀ hK hkArm hShield
    hε hc₀ hc₀₁ h₁ h₂ h₃
  exact ⟨E,hE,γ,hγ,fun {s} hs => eq9 hs (crosscutTwoSides hs)⟩

end
end KiwiLean.R404.Triangular
