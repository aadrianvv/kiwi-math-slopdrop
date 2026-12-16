import KiwiLean.R404.TriangularShortcutGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! R404 SHORTCUTS §2: the ordinary six-arm exponent greater than
two pays for the actual grid cardinality and gives a genuine
positive shortcut failure power. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem measureReal_badShortcut_power {B s t T : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (hs : 0 < s) (hsB : s ≤ B) (hst : 2*s+1 < t) (htT : t+1 ≤ T)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hSix : ∀ i : boxAround 0 (B/s+1),
      (siteLaw p).real {ω | AnnularShortcutSixArms ω (shortcutGridCenter s i.val) (2*s+1) t} ≤
        C * (((2*s+1 : ℕ) : ℝ)/(t : ℝ))^(2+β)) :
    (siteLaw p).real (badShortcutEvent B s t T) ≤
      25*C*(3 : ℝ)^(2+β)*((B : ℝ)/(t : ℝ))^2*((s : ℝ)/(t : ℝ))^β := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht : 0 < t := by omega
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hRatio : 1 ≤ (B : ℝ)/(s : ℝ) :=
    (le_div_iff₀ hs').2 (by simpa only [one_mul] using (show (s : ℝ) ≤ (B : ℝ) by exact_mod_cast hsB))
  have hDiv : ((B/s : ℕ) : ℝ) ≤ (B : ℝ)/(s : ℝ) :=
    (le_div_iff₀ hs').2 (by exact_mod_cast Nat.div_mul_le_self B s)
  have hCard : ((2*(B/s+1)+1 : ℕ) : ℝ) ≤ 5*((B : ℝ)/(s : ℝ)) := by
    push_cast
    linarith only [hDiv,hRatio]
  have hR : (((2*s+1 : ℕ) : ℝ)/(t : ℝ)) ≤ 3*((s : ℝ)/(t : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show 2*s+1 ≤ 3*s by omega)) ht'.le
  have hUF := measureReal_badShortcut_le_cover p hs hst htT hSix
  refine hUF.trans ?_
  calc
    _ ≤ (5*((B : ℝ)/(s : ℝ)))^2 * (C*(3*((s : ℝ)/(t : ℝ)))^(2+β)) := by
      exact mul_le_mul ((sq_le_sq₀ (by positivity) (by positivity)).2 hCard)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR (by linarith only [hβ])) hC)
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (div_nonneg hs'.le ht'.le),
        Real.rpow_add (div_pos hs' ht'),Real.rpow_two]
      field_simp [hs'.ne',ht'.ne']
      ring

#print axioms measureReal_badShortcut_power

end KiwiLean.R404.Triangular
