module

public import KiwiLean.P5a.ClockCoarse
public import KiwiLean.P5a.ClockBlockComparison

/-!
# Coarse levels under a uniform integer clock bound

The interval comparison gives a bound for every monotone schedule,
including an optimizer.
-/

@[expose] public section

namespace KiwiLean.P5a.ClockGrid

open Finset Real
open scoped BigOperators

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d m s : ℕ} {r : ℤ}
    {C L ρ M : ℝ}

theorem IntervalComparison.coarse (he : IntervalComparison K S n r (2^d) C L)
    (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : Monotone z) (hm : m < d) : CoarseComparison K S z n r d m (4 * C) L :=
  fun p b => child_clock_comparison hK hC hL he hz hm p b

theorem IntervalComparison.mean_change (he : IntervalComparison K S n r (2^d) C L)
    (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : IsSchedule r (2^d) z) (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hs : s ≤ d) :
    |(𝔼 p, density K S z n r d s p) - (𝔼 p, density K S z n r d 0 p)| ≤
      8 * C * (√(ρ * L) + L) * s := by
  rw [show 8 * C = 2 * (4 * C) by ring]
  exact coarse_mean_change hK (by positivity) hL hz hρ hs
    (fun _ hm => he.coarse hK hC hL hz.1 (hm.trans_le hs))

theorem IntervalComparison.mean_bound (he : IntervalComparison K S n r (2^d) C L)
    (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M)
    (hz : IsSchedule r (2^d) z) (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hs : s ≤ d) :
    (𝔼 p, density K S z n r d s p) ≤
      (n : ℝ) * M / ((2 : ℝ)^d)^2 + 8 * C * (√(ρ * L) + L) * s := by
  linarith only [(abs_le.mp (he.mean_change hK hC hL hz hρ hs)).2,
    density_root (n := n) (S := S) hM hz]

end KiwiLean.P5a.ClockGrid
