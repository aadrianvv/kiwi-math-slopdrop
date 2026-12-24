import KiwiLean.P5a.DualFinite
import KiwiLean.P5a.LaunchSafe

/-! Interface between the forest replay and the conditional launch
argument. The crossing index decreases with chronological time. -/
namespace KiwiLean.P5a.Replay
open Crossing.Dual Crossing.Dual.Launch Filter

def OrderedRows (N W B : ℕ) (R d c C : ℝ) : Prop :=
  ∃ (row : (Fin N → Bool) → Finset ℕ) (ord : (Fin N → Bool) → ℕ → ℕ),
    c*(W:ℝ)*B ≤ ∑ w, ((row w).card:ℝ) * (1/2:ℝ)^N ∧
    ∀ w, (row w).card ≤ W*B ∧ ∀ k ∈ row w, k < N ∧ expand w k = true ∧
      controlled R d C N k (expand w) ∧ ord w k < B ∧ ∀ l ∈ row w, l < k →
      ((site R N (expand w) (k+1) = site R N (expand w) (l+1) ∧ ord w k < ord w l) ∨
       site R N (expand w) (k+1)+R ≤ site R N (expand w) (l+1))

def HasRows : Prop :=
  ∃ (L : ℕ) (c C : ℝ), 0 < L ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ h : ℕ in atTop,
    ∀ B : ℕ, 2 ≤ B → 2 * (Real.log ((2:ℝ)^h)) ^ (3/2:ℝ) ≤ B →
      (B:ℝ) ≤ 4 * (Real.log ((2:ℝ)^h)) ^ (3/2:ℝ) →
      ∀ R d : ℝ, 1 ≤ R → OrderedRows (L*(2^h)^2) (2^h) B R d c C

end KiwiLean.P5a.Replay
