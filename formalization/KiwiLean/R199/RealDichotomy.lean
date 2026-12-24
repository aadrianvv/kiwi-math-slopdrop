import KiwiLean.R199.DyadicDescent
import KiwiLean.R199.UniformAvoidance

/-!
# An unconditional reduction to two real-sign obstructions

For every dense parity set A one of two alternatives holds:
* a real sign with at least 1/3 reciprocal mass of negative primes
  has strictly more positive points than the size of A, by a
  fixed absolute density;
* a real sign has at least as many negative points as A up to an
  arbitrarily small fractional error, with a bonus paying for any
  original points missed by that sign.

No real-spectrum hypothesis is needed for this dichotomy.
-/

namespace KiwiLean.R199

open Finset Filter
noncomputable section

theorem size_diff (A B : Finset ℕ) :
    (A.card:ℝ) ≤ B.card + ((A \ B).card:ℝ) := by
  apply union_bound
  intro n hn
  by_cases b : n ∈ B
  · exact mem_union_left _ b
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,b⟩)

theorem diff_triangle (A B D : Finset ℕ) :
    ((A \ D).card:ℝ) ≤ (A \ B).card + ((B \ D).card:ℝ) := by
  apply union_bound
  intro n hn
  obtain ⟨ha, hd⟩ := mem_sdiff.mp hn
  by_cases hb : n ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, hd⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hb⟩)

theorem real_dichotomy :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ A ⊆ segment N, EqualParity A → 33/40*(N:ℝ) ≤ A.card →
        (∃ h : Sign, 1/3 ≤ mass (h.negPrimes N) ∧
          A.card + κ*N ≤ ((h.positive N).card : ℝ)) ∨
        (∃ h : Sign, A.card + ((A \ h.negative N).card:ℝ)/8 ≤
          (h.negative N).card + ε*N) := by
  obtain ⟨C, one, cert⟩ := dyadic_certificate
  obtain ⟨κ, kp, avoid⟩ := uniform_avoidance C one
  refine ⟨κ/2, by positivity, ?_⟩
  intro ε ep
  let δ := min (1/1000) (min (κ/8) (ε/4))
  have pos : 0 < δ := by unfold δ; positivity
  filter_upwards [cert δ pos, avoid, eventually_few_primes pos, eventually_gt_atTop 0]
    with N dyad safe few big
  intro A sub par large
  obtain ⟨g, hg, bound, loss⟩ := dyad A sub par large
  have neutral : κ*N ≤ ((g.neutral N).card:ℝ) :=
    safe (g.support N) (filter_subset _ _) bound
  have nonneg : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have small := mul_le_mul_of_nonneg_right (show δ ≤ 1/1000 from min_le_left _ _) nonneg
  have low := mul_le_mul_of_nonneg_right
    (show δ ≤ κ/8 from (min_le_right _ _).trans (min_le_left _ _)) nonneg
  have err := mul_le_mul_of_nonneg_right
    (show δ ≤ ε/4 from (min_le_right _ _).trans (min_le_right _ _)) nonneg
  have target := size_diff A (g.target N)
  by_cases first : ∃ h : Sign, 1/3 ≤ mass (h.negPrimes N) ∧
      A.card + (κ/2)*N ≤ ((h.positive N).card:ℝ)
  · exact Or.inl first
  apply Or.inr
  have smallMass (h : Sign) (hh : A.card + (κ/2)*N ≤ ((h.positive N).card:ℝ)) :
      mass (h.negPrimes N) < 1/3 :=
    lt_of_not_ge (fun large => first ⟨h, large, hh⟩)
  have last := Phase.descend hg (N := N) big (by linarith) (by linarith)
    (by linarith) smallMass
  obtain ⟨h, gain, cost⟩ := Phase.finish last
  exact ⟨h, by linarith [diff_triangle A (g.target N) (h.negative N)]⟩

end
end KiwiLean.R199
