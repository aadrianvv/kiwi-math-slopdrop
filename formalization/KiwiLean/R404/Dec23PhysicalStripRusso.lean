import KiwiLean.R404.Dec23WindowScaleFromCritical
import KiwiLean.R398.Dec23CriticalStripWindows

/-! Preserve every ordinary strip probability from the true native critical 803:1 RSW bound by the exact finite Russo sum. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RectPivotal
open Set Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem record_stripWindow_scale {Λ K B : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K) (B0 : 0<B) :
    ∃ δ q : ℝ, 0<δ ∧ 0<q ∧ 803*δ≤B ∧
      ∀ {R : ℝ}, 1≤δ*R → ∀ {p : Set.Icc (0:ℝ) 1},
      |(p:ℝ)-1/2| ≤Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1,
        (u:ℝ)∈Ioo (min (p:ℝ) (1/2)) (max (p:ℝ) (1/2)) → RectArmPower u ⌊B*R⌋₊ K) →
      StripWindow p q ⌊δ*R⌋₊ :=
  record_stripWindow_scale_given_windows record_critical_strip_windows Λ0 K1 B0

#print axioms record_stripWindow_scale
end KiwiLean.R404.Triangular.RectPivotal
end
