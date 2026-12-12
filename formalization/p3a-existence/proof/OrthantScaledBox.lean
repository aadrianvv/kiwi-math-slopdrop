import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace KiwiLean.P3a

/-- At sufficiently large scales, an open rational interval contains
an entire block of any prescribed finite length beyond any prescribed cutoff. -/
theorem scaled_rat_interval_nat_block (l u : ℚ) (hl : 0 < l) (hlu : l < u)
    (F M : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∃ a : ℕ, F ≤ a ∧
      ∀ k : ℕ, k < M → (n : ℚ) * l < (a + k : ℕ) ∧ ((a + k : ℕ) : ℚ) < n * u := by
  let B₁ : ℤ := ⌈(F : ℚ) / l⌉
  let B₂ : ℤ := ⌈((M+1 : ℕ) : ℚ) / (u-l)⌉
  refine ⟨max B₁.toNat B₂.toNat, fun n hn => ?_⟩
  have hn₁ : ((B₁ : ℤ) : ℚ) ≤ n := by
    exact_mod_cast (Int.self_le_toNat B₁).trans (by exact_mod_cast (le_max_left B₁.toNat B₂.toNat).trans hn : (↑B₁.toNat : ℤ) ≤ n)
  have hn₂ : ((B₂ : ℤ) : ℚ) ≤ n := by
    exact_mod_cast (Int.self_le_toNat B₂).trans (by exact_mod_cast (le_max_right B₁.toNat B₂.toNat).trans hn : (↑B₂.toNat : ℤ) ≤ n)
  have hF : (F : ℚ) ≤ n*l :=
    (div_le_iff₀ hl).mp ((Int.le_ceil _).trans hn₁)
  have hM : ((M+1 : ℕ) : ℚ) ≤ n*(u-l) :=
    (div_le_iff₀ (sub_pos.mpr hlu)).mp ((Int.le_ceil _).trans hn₂)
  let t : ℤ := ⌊(n : ℚ)*l⌋
  have ht : 0 ≤ t := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hl.le)
  let a := t.toNat+1
  have ha : (a : ℚ) = (t : ℚ)+1 := by
    rw [show (a : ℚ) = (t.toNat : ℚ) + 1 by simp [a]]
    exact congrArg (· + 1) (by exact_mod_cast Int.toNat_of_nonneg ht)
  have hlt : n*l < (a : ℚ) := by
    rw [ha]
    exact Int.lt_floor_add_one _
  have hay : (a : ℚ) ≤ (n : ℚ)*l+1 := by
    rw [ha]
    exact add_le_add_left (Int.floor_le ((n : ℚ)*l)) 1
  refine ⟨a, by exact_mod_cast hF.trans hlt.le, fun k hk => ?_⟩
  push_cast
  have hkn : (k : ℚ) < M := by exact_mod_cast hk
  constructor
  · linarith [show (0:ℚ) ≤ k by positivity]
  · push_cast at hM
    nlinarith only [hkn, hay, hM]

#print axioms scaled_rat_interval_nat_block
end KiwiLean.P3a
