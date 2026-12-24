import KiwiLean.R007.LowDyadicSampler

/-! # Exact partition probabilities bounded by discrete Gaussian persistence

The windows cover the first 2^j letters. The error from the strong
coupling costs an arbitrary even moment p. The parameter R controls
the tradeoff between that probability and the size of the barrier.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier BlockApprox

def barrier (j K H : ℕ) (a R : ℝ) :=
  cost*a*√(H:ℝ) + 2*((j+1:ℝ)*(2*R))*(K:ℝ)^(-(1/192:ℝ))

def couplingCost (j p : ℕ) (R : ℝ) := 2*((j+1:ℝ)*(slabC p/R^p))

theorem discrete_gaussian_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ j K H : ℕ,
      (2:ℝ)^j ≤ sideCut * temperature n / 2 → 0 < K → H ≤ 2^j →
      ∀ a R : ℝ, 0 ≤ a → a ≤ 1/2 → 0 < R →
      ∀ p : ℕ, 96 ≤ p → Even p →
      (conjugateProbability n).toReal ≤ B *
        (whitePrice (temperature_pos n) (2^j) K H (barrier j K H a R) +
          couplingCost j p R + shortCost n + exp (-(a^2*2^j))) := by
  obtain ⟨B,hb,h⟩ := low_survival_transfer
  refine ⟨B,hb,?_⟩
  filter_upwards [h] with n hn
  intro j K H hfit hk hh a R ha hu hr p hp he
  have hm := temperature_pos n
  have h2 : (2:ℝ)^j ≤ temperature n :=
    hfit.trans (by linarith [mul_le_mul_of_nonneg_right cut_le_one hm.le])
  obtain ⟨A⟩ := initial_windows hm j h2 hp he hr
  have ht := hn (2^j) H (by positivity) (by exact_mod_cast hfit) hh a _ ha hu le_rfl
  push_cast at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hb.le
  exact add_le_add (add_le_add (A.transfer (by positivity) hk _) le_rfl) le_rfl

#print axioms discrete_gaussian_upper
end KiwiLean.R007.Switch.Low
