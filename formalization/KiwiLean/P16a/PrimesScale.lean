module

public import KiwiLean.P16a.Growth
public import KiwiLean.P16a.PrimesGrowth

/-! Comparing prime supplies and demands on polynomial scales. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter
open scoped Nat.Prime

/-- A demand on a strictly smaller polynomial scale can be met by primes
up to a cutoff of positive exponent. -/
theorem Growth.lt_primeCounting {u v : ℕ → ℕ} {a b : ℝ} (hu : Growth u a)
    (hv : Growth v b) (hb : 0 < b) (hab : a < b) :
    ∀ᶠ n in atTop, u n < π (v n) := by
  obtain ⟨x, hx, hxb⟩ := exists_between (max_lt hb hab)
  obtain ⟨hx₀, hax⟩ := max_lt_iff.mp hx
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  filter_upwards [hu.lt (Growth.floor hx₀) hax, (Growth.floor (hx₀.trans hxy)).lt hv hyb,
    eventually_rpow_le_primeCounting hx₀ hxy] with n hu' hv' hp
  have hp' : ⌊(n : ℝ) ^ x⌋₊ ≤ π ⌊(n : ℝ) ^ y⌋₊ :=
    Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans hp)
  refine hu'.trans_le (hp'.trans ?_)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_le_card (Nat.primesLE_mono hv'.le)

theorem Growth.natSqrt : Growth Nat.sqrt (1 / 2) := by
  simpa only [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt] using
    Growth.floor (by norm_num : (0 : ℝ) < 1 / 2)

end KiwiLean.P16a
