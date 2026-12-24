import KiwiLean.S0333.Projection
import KiwiLean.S0333.Routing

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators Real

noncomputable section

open FinPath

abbrev halfN (K : ℕ) : ℕ := 2 ^ (K - 3)

abbrev halfT (K : ℕ) : ℕ := halfN K + 1

instance (K : ℕ) : NeZero (halfT K) := ⟨by simp [halfT]⟩

lemma two_pow_mul_half_pow (m : ℕ) : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
  rw [← mul_pow]
  norm_num

lemma halfN_mul_half_pow {K : ℕ} (hK : 3 ≤ K) :
    (halfN K : ℝ) * (1 / 2) ^ (K - 1) = 1 / 4 := by
  rw [show K - 1 = (K - 3) + 2 by omega, pow_add]
  push_cast
  calc
    (2 : ℝ) ^ (K - 3) * ((1 / 2) ^ (K - 3) * (1 / 2) ^ 2) =
        ((2 : ℝ) ^ (K - 3) * (1 / 2) ^ (K - 3)) * (1 / 4) := by ring
    _ = 1 / 4 := by rw [two_pow_mul_half_pow]; norm_num

theorem s0333_one_third_sqrt_family (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    (1 / 16 : ℝ) * Real.sqrt (Fintype.card (State (halfT K) K) : ℝ) ≤
      expectedHitAge (stepMass (1 / 3)) (fun s => s = none)
        (topRoot (T := halfT K) (K := K) (by simp [halfT])) (halfT K) := by
  classical
  let a : ℝ := 2 ^ (K - 3)
  let b : ℝ := 2 ^ K
  let N : ℝ := 1 + (a + 1) * (b - 1)
  have ha1 : 1 ≤ a := by
    have h : 1 ≤ 2 ^ (K - 3) := Nat.one_le_pow _ _ (by omega)
    change (1 : ℝ) ≤ (2 : ℝ) ^ (K - 3)
    exact_mod_cast h
  have ha2 : 1 ≤ a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb : b = 8 * a := by
    dsimp [a, b]
    rw [show K = (K - 3) + 3 by omega, pow_add]
    norm_num
    ring
  have hcard : (Fintype.card (State (halfT K) K) : ℝ) = N := by
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by omega)
    rw [card_State]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [Nat.cast_sub hpow]
    simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [N, a, b, halfT, halfN]
  have hN : N ≤ b ^ 2 := by
    calc
      N = 1 + (a + 1) * (b - 1) := rfl
      _ ≤ 1 + (2 * a) * b := by
        gcongr <;> linarith
      _ = 1 + 16 * a ^ 2 := by rw [hb]; ring
      _ ≤ b ^ 2 := by rw [hb]; nlinarith
  have hsqrt : Real.sqrt N ≤ b := by
    rw [← Real.sqrt_sq (show 0 ≤ b by dsimp [b]; positivity)]
    exact Real.sqrt_le_sqrt hN
  have hE := expectedHitAge_topRoot_succ_lower (K := K) (p := 1 / 3) (ρ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (halfN K) (by rw [halfN_mul_half_pow hK])
  rw [hcard]
  calc
    (1 / 16 : ℝ) * Real.sqrt N ≤ (1 / 16 : ℝ) * b := by gcongr
    _ ≤ 3 * (a + 1) / 4 := by rw [hb]; linarith
    _ ≤ expectedHitAge (stepMass (1 / 3)) (fun s => s = none)
        (topRoot (T := halfT K) (K := K) (by simp [halfT])) (halfT K) := by
      simpa [a, halfT, Nat.cast_add, Nat.cast_one] using hE

lemma halfN_le_card (K : ℕ) (hK : 3 ≤ K) :
    halfN K ≤ Fintype.card (State (halfT K) K) := by
  rw [card_State]
  dsimp [halfT]
  calc
    halfN K ≤ halfN K + 1 := by omega
    _ = (halfN K + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (halfN K + 1) * (2 ^ K - 1) := Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.one_lt_two_pow (by omega)))
    _ ≤ 1 + (halfN K + 1) * (2 ^ K - 1) := by omega

lemma exists_large_half_family (B : ℕ) :
    ∃ K ≥ 3, B < Fintype.card (State (halfT K) K) := by
  let K := B + 3
  have hpow : B < 2 ^ B := Nat.lt_two_pow_self (n := B)
  have hKB : K - 3 = B := by dsimp [K]; omega
  have hhalf : halfN K = 2 ^ B := by dsimp [halfN]; rw [hKB]
  have hle := halfN_le_card K (by dsimp [K]; omega)
  rw [hhalf] at hle
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  exact lt_of_lt_of_le hpow hle

theorem s0333_one_third_counterexample_family (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    cutKappa (halfT K) K (1 / 3) ≤ 6 ∧
      (1 / 16 : ℝ) * Real.sqrt (Fintype.card (State (halfT K) K) : ℝ) ≤
        expectedHitAge (stepMass (1 / 3)) (fun s => s = none)
          (topRoot (T := halfT K) (K := K) (by simp [halfT])) (halfT K) :=
  ⟨cutKappa_le_six (halfT K) K, s0333_one_third_sqrt_family K hK⟩

end

end KiwiLean.S0333
