import Mathlib.Tactic

namespace KiwiLean.Wave5_7

def rimOffset (n i j : ℕ) : ℕ := if i ≤ j then j-i else n+j-i
def rimDist (n i j : ℕ) : ℕ := min (rimOffset n i j) (n-rimOffset n i j)
def rimAdj (n a b : ℕ) : Prop :=
  a+1 = b ∨ b+1 = a ∨ (a=0 ∧ b+1=n) ∨ (b=0 ∧ a+1=n)

theorem rimOffset_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : rimOffset n i j < n := by
  unfold rimOffset
  split <;> omega

theorem rimDist_bound {d i j : ℕ} (hi : i < 8*d) (hj : j < 8*d) : rimDist (8*d) i j ≤ 4*d := by
  have H := rimOffset_lt hi hj
  unfold rimDist
  omega

theorem rimDist_zero {n i j : ℕ} (hi : i < n) (hj : j < n) :
    rimDist n i j = 0 ↔ j = i := by
  unfold rimDist rimOffset
  split <;> omega

theorem rimDist_opposite {d i j : ℕ} (hi : i < 8*d) (hj : j < 8*d) :
    rimDist (8*d) i j = 4*d ↔ rimOffset (8*d) i j = 4*d := by
  have H := rimOffset_lt hi hj
  unfold rimDist
  omega

theorem rimDist_lipschitz {n i a b : ℕ} (hi : i < n) (ha : a < n) (hb : b < n)
    (h : rimAdj n a b) :
    rimDist n i b ≤ rimDist n i a + 1 ∧ rimDist n i a ≤ rimDist n i b + 1 := by
  unfold rimDist rimOffset
  rcases h with h | h | ⟨h,h'⟩ | ⟨h,h'⟩ <;> split <;> split <;> omega

theorem rimOffset_opposite_unique {d i a b : ℕ} (ha : a < 8*d) (hb : b < 8*d)
    (hA : rimOffset (8*d) i a = 4*d) (hB : rimOffset (8*d) i b = 4*d) :
    a = b := by
  unfold rimOffset at hA hB
  split at hA <;> split at hB <;> omega

#print axioms rimDist_lipschitz
end KiwiLean.Wave5_7
