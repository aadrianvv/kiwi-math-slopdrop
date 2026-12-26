import KiwiLean.S0009.WalkTest
import KiwiLean.S0009.SimpleExists

/-! Shi–Tóth's test with hypotheses only on the positive indices.
The summand at zero is zero by the real division convention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory

theorem shi_toth_integral_test {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    {a : ℕ → ℝ} (h : MonotoneOn a (Ici 1)) (p : ∀ i ≥ 1, 0 < a i) :
    (Summable (term a) → ∀ᵐ w ∂μ, ∀ᶠ n in atTop,
      ∀ z, Favourite w n z → (z:ℝ) < a n * √n) ∧
    (¬ Summable (term a) → ∀ᵐ w ∂μ, ∃ᶠ n in atTop,
      ∀ z, Favourite w n z → a n * √n < z) := by
  let b (i : ℕ) := a (max i 1)
  have hm : Monotone b := fun i j e =>
    h (mem_Ici.mpr (le_max_right i 1)) (mem_Ici.mpr (le_max_right j 1)) (max_le_max e le_rfl)
  have eq (n : ℕ) (hn : 1 ≤ n) : b n = a n := congrArg a (max_eq_left hn)
  have E : term b = term a := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term]
    · unfold term
      rw [eq n hn]
  have H := S.favourite_site_test hm (fun i => p _ (le_max_right i 1))
  rw [E] at H
  constructor
  · intro hs
    filter_upwards [H.1 hs] with w hw
    filter_upwards [hw, eventually_ge_atTop 1] with n he hn
    rwa [eq n hn] at he
  · intro hs
    filter_upwards [H.2 hs] with w hw
    refine (hw.and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro n ⟨he, hn⟩
    rwa [eq n hn] at he

#print axioms shi_toth_integral_test
#print axioms Simple.favourite_site_test

end KiwiLean.S0009
