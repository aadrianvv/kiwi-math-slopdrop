import KiwiLean.P15c.DigitsStar

/-! The integer count obstruction and the multiplicative cost of truncation. -/
namespace KiwiLean.P15c
open Finset

variable {V F : Type} [Fintype V] {s q : ℕ} {U P : V → Fin s → ℝ} {N D : ℝ}

/-- On nonnegative points the star bound is precisely the error bound on
all half-open boxes anchored at the origin. -/
theorem starBound_iff_boxError (hu : ∀ x j, 0 ≤ U x j) :
    StarBound U N D ↔ ∀ a : Fin s → ℝ, (∀ j, 0 ≤ a j) → (∀ j, a j ≤ 1) →
      |boxError U N 0 a| ≤ D := by
  simp [StarBound, boxError, hu]

private lemma half_le_abs (n : ℕ) : 1 / 2 ≤ |(n : ℝ) - 1 / 2| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact le_trans (by linarith only [hn']) (le_abs_self _)

/-- A box of expected count one half has error at least one half because
its actual count is an integer. This also covers repeated points. -/
theorem StarBound.half (h : StarBound U N D) (hs : 1 ≤ s) (hN : 1 ≤ N) : 1 / 2 ≤ D := by
  classical
  let i : Fin s := ⟨0, hs⟩
  let a := fun j : Fin s ↦ if j = i then 1 / (2 * N) else 1
  have hNpos := zero_lt_one.trans_le hN
  have hlo (j : Fin s) : 0 ≤ a j := by unfold a; split <;> positivity
  have hhi (j : Fin s) : a j ≤ 1 := by
    unfold a
    split
    · exact (div_le_one (by positivity)).mpr (by linarith)
    · exact le_rfl
  have hprod : N * ∏ j, a j = 1 / 2 := by
    rw [show (∏ j, a j) = 1 / (2 * N) from Fintype.prod_ite_eq' i (fun _ => 1 / (2 * N))]
    field_simp
  have b := h a hlo hhi
  simp_rw [hprod, Fintype.prod_ite_zero, prod_const_one] at b
  rw [sum_boole] at b
  exact (half_le_abs _).trans b

/-- Rounding each coordinate down by at most 1/N costs at most a factor
of 1+2s, including equality at the upper end of a digit interval. -/
theorem StarBound.truncated (h : StarBound U N D) (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hu : ∀ x j, U x j < 1) (hl : ∀ x j, P x j ≤ U x j)
    (hh : ∀ x j, U x j ≤ P x j + 1 / N) :
    StarBound P N ((1 + 2 * s) * D) := by
  have htr := h.truncate (zero_lt_one.trans_le hN) hu hl hh
  have hcost : D + s ≤ (1 + 2 * s) * D := by
    linarith only [mul_le_mul_of_nonneg_left (h.half hs hN) (Nat.cast_nonneg (α := ℝ) s)]
  exact fun a ha ha' ↦ (htr a ha ha').trans hcost

/-- The box discrepancy estimate for digital truncations in the setup. The nominal
mass q^m suffices for the comparison, independently of the size of V. -/
theorem StarBound.truncated_box [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    {c : Fin s → ℕ → Module.Dual F V} {σ : (Fin s × ℕ) → F ≃ Fin q}
    (h : StarBound U ((q : ℝ)^m) D) (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hu : ∀ x j, U x j < 1) (hl : ∀ x j, digitalPoint m c σ x j ≤ U x j)
    (hh : ∀ x j, U x j ≤ digitalPoint m c σ x j + 1 / (q : ℝ)^m)
    {lo hi : Fin s → ℝ} (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, hi j ≤ 1)
    (hle : ∀ j, lo j ≤ hi j) :
    |boxError (digitalPoint m c σ) ((q : ℝ)^m) lo hi| ≤ 2^s * ((1 + 2 * s) * D) := by
  have hN : 1 ≤ (q : ℝ)^m := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  exact (h.truncated hs hN hu hl hh).box hlo hhi hle

end KiwiLean.P15c
