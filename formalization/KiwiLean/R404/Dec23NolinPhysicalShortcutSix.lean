import KiwiLean.R404.TriangularShortcutAnnularTests
import KiwiLean.R398.ArmDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Change a genuine, same-scale physical six-arm bound to the
small-fraction-of-a-compact-window form required by the shortcut
limit. There is no characteristic-length product in this implication. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm
private theorem fraction_for_six {e Λ : ℝ} (ep : 0<e) (Λn : 0≤Λ) :
    ∃ d : ℝ, 0<d ∧ d≤1 ∧ Λ*d^(3/4:ℝ)≤e := by
  have lp : 0<Λ+1 := by linarith
  have yp : 0<e/(Λ+1) := div_pos ep lp
  let d := min 1 ((e/(Λ+1))^(4/3:ℝ))
  have p := Real.rpow_pos_of_pos yp (4/3:ℝ)
  have dp : 0<d := lt_min zero_lt_one p
  refine ⟨d,dp,min_le_left _ _,?_⟩
  have bound : d^(3/4:ℝ) ≤ e/(Λ+1) := by
    calc _ ≤ ((e/(Λ+1))^(4/3:ℝ))^(3/4:ℝ) :=
             Real.rpow_le_rpow dp.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [← Real.rpow_mul yp.le]; norm_num
  have f : (Λ+1)*(e/(Λ+1))=e := by field_simp
  exact (mul_le_mul_of_nonneg_left bound Λn).trans ((mul_le_mul_of_nonneg_right
    (by linarith : Λ≤Λ+1) yp.le).trans_eq f)

theorem shortcut_six_from_measured_window {e C β:ℝ}(ep:0<e)(c0:0≤C)(betap:0<β)
    (S:∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β)):
    ∀ Λ : ℝ, 0≤Λ → ∃ d C β' : ℝ, 0<d ∧ d≤1 ∧ 0≤C ∧ 0<β' ∧ ∀ᶠ R : ℝ in atTop,
      ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      ∀ (z : Site) (s t : ℕ), 0<s → s<t → (t:ℝ)≤d*R →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β') := by
  intro Λ Λ0
  obtain ⟨d,dp,d1,de⟩ := fraction_for_six ep Λ0
  refine ⟨d,C,β,dp,d1,c0,betap,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  intro p near z s t sp st ht
  apply S z s t sp st p
  have re := Real.rpow_pos_of_pos rp (3/4:ℝ)
  calc |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)
      ≤ (Λ*R^(-(3/4:ℝ)))*(d*R)^(3/4:ℝ) := mul_le_mul near
         (Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num))
         (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = Λ*d^(3/4:ℝ) := by
      rw [Real.rpow_neg rp.le,Real.mul_rpow dp.le rp.le]; field_simp
    _ ≤ e := de

#print axioms shortcut_six_from_measured_window
end KiwiLean.R404.Triangular.Nolin