module

public import KiwiLean.P5a.FineReduction
public import KiwiLean.P5a.ClockPreliminary
public import KiwiLean.P5a.ClockUniform

/-! Only dyadic density parameters between L^(3/2) and a constant
times L^3 need to be covered by the estimates for the fine levels. -/
@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open MeasureTheory Real Finset

def FineEstimates (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (r : ℤ)
    (d : ℕ) (L M C B : ℝ) : Prop :=
  ∀ z, IsSchedule r (2^d) z → occupation K S n r (2^d) = scheduleScore K S n z →
    ∀ j : ℕ, L^(3/2:ℝ) ≤ (2:ℝ)^j →
    (2:ℝ)^j ≤ 2 * (2*M + 256*C^2 + 32*C) * L^3 →
    occupation K S n r (2^d) / (2 : ℝ)^d ≤ (2:ℝ)^j →
    (2:ℝ)^j / 2 ≤ occupation K S n r (2^d) / (2 : ℝ)^d →
    Nonempty (FineControl (density K S z n r d) ((2:ℝ)^j) B (start L) d)

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {r : ℤ} {d n : ℕ} {C M B L : ℝ}

theorem IntervalComparison.sharp (he : IntervalComparison K S n r (2^d) C L)
    (hK : ∀ x, 0 ≤ K x) (hMass : ∀ x : ℝ, ∀ I : Finset ℤ, ∑ i ∈ I, K (x - i) ≤ M)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2*L) (hs : start L ≤ d) (hn : n ≤ (2^d)^2)
    (hf : FineEstimates K S n r d L M C B) :
    occupation K S n r (2^d) / (2 : ℝ)^d ≤ upperConstant M (4*C) B * L^(3/2:ℝ) := by
  have hM : 0 ≤ M := by simpa using hMass 0 ∅
  have hl := zero_le_one.trans hL
  by_cases h : 1 ≤ occupation K S n r (2^d) / (2 : ℝ)^d
  · obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
    obtain ⟨z,hz,hmax⟩ := occupation_attained K S n r (by positivity : 0 < 2^d)
    have hu : (2:ℝ)^(j+1)/2 ≤ occupation K S n r (2^d) / (2 : ℝ)^d := by
      rwa [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine occupation_of_fine hK hM hMass (C := 4*C) (by positivity) hB hL hd hs hn hz hmax
      hj'.le hu (fun _ hm => he.coarse hK hC hl hz.1 (hm.trans_le hs)) ?_
    intro hρ
    refine hf z hz hmax (j+1) hρ ?_ hj'.le hu
    have hc := he.preliminary hK hC hL hd (by exact_mod_cast hn) hMass
    linarith only [hu,hc]
  exact (not_le.mp h).le.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_rpow hL (by norm_num)))

end KiwiLean.P5a.ClockGrid
