import KiwiLean.P5a.LaunchSafe
import KiwiLean.P5a.DualFinite
import KiwiLean.P5a.TinyKilled

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

/-- A row of spatial bins for a fixed sign word. Its retained indices
are k in descending order. Intervals have width exactly 1/√T, so unused
vertical room is harmless. -/
structure Row (R δ K D : ℝ) (N T : ℕ) (w : Fin N → Bool) where
  S : Finset ℕ
  a : ℕ → ℝ
  size : (S.card : ℝ) ≤ D
  edge : ∀ k ∈ S, k < N ∧ expand w k = true ∧ controlled R (δ*R) K N k (expand w)
  bin : ∀ k ∈ S, 0 ≤ a k ∧ a k + 1/√T ≤ √T
  order : ∀ k ∈ S, ∀ l ∈ S, l < k →
    site R N (expand w) (k+1) + a k + 1/√T ≤ site R N (expand w) (l+1) + a l

/-- Only deterministic geometry of the fair sign words is required.
No event-tape or walk hypotheses enter this statement. -/
def Rows (F : ℕ → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1/5 →
    ∃ (R : ℕ → ℝ) (K a d c : ℝ), Tendsto R atTop atTop ∧
      0 ≤ K ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ n in atTop, 0 ≤ F n ∧ ∃ N : ℕ, R n ^ 2 * ((N : ℝ)+1) ≤ c*n ∧
        ∃ row : ∀ w : Fin N → Bool, Row (R n) δ K (d*F n) N (band ε (R n)) w,
          a * F n ≤ ∑ w : Fin N → Bool, ((row w).S.card : ℝ) * (1/2:ℝ)^N

end
end KiwiLean.P5a.Crossing.Dual.Launch