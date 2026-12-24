module

public import KiwiLean.S0282.IntegerMass
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

noncomputable section

lemma mul_pow_le_mul_pow_of_one_le {A B k : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k) :
    A * B ^ k ≤ (A * B) ^ k := by
  rw [mul_pow]
  have hApow : A ≤ A ^ k := by
    calc
      A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ k := Nat.pow_le_pow_right (by omega) hk
  exact Nat.mul_le_mul_right _ hApow

lemma explicit_kernel_inequality {D q : ℕ} (hD : 30 ≤ D)
    (hqlow : 4 * D < q) (hqhigh : q ≤ 8 * D) :
    4 * (2 * D ^ 8 + 1) * (D ^ 10 * q) ^ (2 * D ^ 8) < q ^ (D ^ 9) := by
  have hDpos : 0 < D := by omega
  have hD8 : 1 ≤ D ^ 8 := Nat.one_le_pow _ _ hDpos
  let A := 4 * (2 * D ^ 8 + 1)
  let B := (D ^ 10 * q) ^ 2
  let k := D ^ 8
  have hA : A ≤ 12 * D ^ 8 := by
    dsimp [A]
    nlinarith
  have hbase : D ^ 10 * q ≤ 8 * D ^ 11 := by
    calc
      D ^ 10 * q ≤ D ^ 10 * (8 * D) := Nat.mul_le_mul_left _ hqhigh
      _ = 8 * D ^ 11 := by ring
  have hB : B ≤ 64 * D ^ 22 := by
    dsimp [B]
    calc
      (D ^ 10 * q) ^ 2 ≤ (8 * D ^ 11) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = 64 * D ^ 22 := by ring
  have hAB : A * B ≤ 768 * D ^ 30 := by
    calc
      A * B ≤ (12 * D ^ 8) * (64 * D ^ 22) := Nat.mul_le_mul hA hB
      _ = 768 * D ^ 30 := by ring
  have hD5 : 5 ≤ D := by omega
  have h4pow : 4 ^ 5 ≤ 4 ^ D := Nat.pow_le_pow_right (by omega) hD5
  have h768 : 768 < 4 ^ D := by
    norm_num at h4pow
    omega
  have hDpow : D ^ 30 ≤ D ^ D := Nat.pow_le_pow_right hDpos (by omega)
  have hprod : 768 * D ^ 30 < (4 * D) ^ D := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_le h768 hDpow (Nat.pow_pos hDpos)
  have hqpow : (4 * D) ^ D ≤ q ^ D := Nat.pow_le_pow_left (by omega) D
  have hABC : A * B < q ^ D :=
    lt_of_le_of_lt hAB (lt_of_lt_of_le hprod hqpow)
  calc
    4 * (2 * D ^ 8 + 1) * (D ^ 10 * q) ^ (2 * D ^ 8) = A * B ^ k := by
      dsimp [A, B, k]
      rw [pow_mul]
    _ ≤ (A * B) ^ k := mul_pow_le_mul_pow_of_one_le (by dsimp [A]; omega) (by dsimp [k]; exact hD8)
    _ < (q ^ D) ^ k := Nat.pow_lt_pow_left hABC (by dsimp [k]; omega)
    _ = q ^ (D ^ 9) := by
      dsimp [k]
      rw [← pow_mul]
      congr 1
      ring

lemma explicit_kernel_inequality_32 {D q : ℕ} (hD : 0 < D)
    (hqlow : 4 * D < q) (hqhigh : q ≤ 8 * D) :
    4 * (2 * D ^ 8 + 1) * (D ^ 10 * q) ^ (2 * D ^ 8) < q ^ (32 * D ^ 8) := by
  have hD8 : 1 ≤ D ^ 8 := Nat.one_le_pow _ _ hD
  let A := 4 * (2 * D ^ 8 + 1)
  let B := (D ^ 10 * q) ^ 2
  let k := D ^ 8
  have hA : A ≤ 12 * D ^ 8 := by
    dsimp [A]
    nlinarith
  have hbase : D ^ 10 * q ≤ 8 * D ^ 11 := by
    calc
      D ^ 10 * q ≤ D ^ 10 * (8 * D) := Nat.mul_le_mul_left _ hqhigh
      _ = 8 * D ^ 11 := by ring
  have hB : B ≤ 64 * D ^ 22 := by
    dsimp [B]
    calc
      (D ^ 10 * q) ^ 2 ≤ (8 * D ^ 11) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = 64 * D ^ 22 := by ring
  have hAB : A * B ≤ 768 * D ^ 30 := by
    calc
      A * B ≤ (12 * D ^ 8) * (64 * D ^ 22) := Nat.mul_le_mul hA hB
      _ = 768 * D ^ 30 := by ring
  have h768 : 768 < 4 ^ 32 := by norm_num
  have hDpow : D ^ 30 ≤ D ^ 32 := Nat.pow_le_pow_right hD (by omega)
  have hprod : 768 * D ^ 30 < (4 * D) ^ 32 := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_le h768 hDpow (Nat.pow_pos hD)
  have hqpow : (4 * D) ^ 32 ≤ q ^ 32 := Nat.pow_le_pow_left (by omega) 32
  have hABC : A * B < q ^ 32 :=
    lt_of_le_of_lt hAB (lt_of_lt_of_le hprod hqpow)
  calc
    4 * (2 * D ^ 8 + 1) * (D ^ 10 * q) ^ (2 * D ^ 8) = A * B ^ k := by
      dsimp [A, B, k]
      rw [pow_mul]
    _ ≤ (A * B) ^ k := mul_pow_le_mul_pow_of_one_le (by dsimp [A]; omega) hD8
    _ < (q ^ 32) ^ k := Nat.pow_lt_pow_left hABC (by omega)
    _ = q ^ (32 * D ^ 8) := by dsimp [k]; rw [← pow_mul]

structure ExplicitShellConstruction (D : ℕ) where
  q : ℕ
  R : ℕ
  prime : Nat.Prime q
  q_lower : 4 * D < q
  q_upper : q ≤ 8 * D
  sphere_lower : ((box D (D ^ 10)).card : ℝ) / (D ^ 10 * D ^ 2 + 1 : ℕ) ≤
    (sphere D (D ^ 10) R).card
  construction : FiniteShellConstruction D (D ^ 10) R q (32 * D ^ 8) (2 * D ^ 8) (D ^ 8)

lemma exists_explicitShellConstruction {D : ℕ} (hD : 200 ≤ D) :
    Nonempty (ExplicitShellConstruction D) := by
  classical
  obtain ⟨q, hqprime, hqlow, hqhigh⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4 * D) (by omega)
  have hqhigh' : q ≤ 8 * D := by omega
  obtain ⟨R, _, hsphere⟩ := exists_large_sphere_real D (D ^ 10)
  have hboxpos : 0 < (box D (D ^ 10)).card := by rw [card_box]; positivity
  have hfrac : (0 : ℝ) < ((box D (D ^ 10)).card : ℝ) / (D ^ 10 * D ^ 2 + 1 : ℕ) :=
    div_pos (by exact_mod_cast hboxpos) (by positivity)
  have hE : 0 < (sphere D (D ^ 10) R).card := by
    have hN : (0 : ℝ) < (sphere D (D ^ 10) R).card := lt_of_lt_of_le hfrac hsphere
    exact_mod_cast hN
  have : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hconstruction : Nonempty
      (FiniteShellConstruction D (D ^ 10) R q (32 * D ^ 8) (2 * D ^ 8) (D ^ 8)) :=
    exists_finiteShellConstruction (by omega) hE (by positivity) (by positivity)
      (by exact_mod_cast hqlow) (by push_cast; ring)
      (explicit_kernel_inequality_32 (by omega) hqlow hqhigh')
  exact ⟨{
    q := q
    R := R
    prime := hqprime
    q_lower := hqlow
    q_upper := hqhigh'
    sphere_lower := hsphere
    construction := hconstruction.some
  }⟩

lemma explicit_box_lower {D q : ℕ} (hD : 200 ≤ D) (hqhigh : q ≤ 8 * D) :
    2 * D ^ (D ^ 10) * q ^ (32 * D ^ 8) * (D ^ 12 + 1) ≤
      (2 * D + 1) ^ (D ^ 10) := by
  have hDpos : 0 < D := by omega
  let P := 2 * (D ^ 12 + 1)
  let E := D ^ (D ^ 2)
  let B := (8 * D) ^ 32
  let C := (2 * D + 1) ^ (D ^ 2)
  let k := D ^ 8
  have hk : 1 ≤ k := by dsimp [k]; exact Nat.one_le_pow _ _ hDpos
  have hQ : q ^ (32 * D ^ 8) ≤ B ^ k := by
    dsimp [B, k]
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hqhigh 32) _
  have hDpow : D ^ (D ^ 10) = E ^ k := by
    dsimp [E, k]
    rw [show D ^ 10 = D ^ 2 * D ^ 8 by ring, pow_mul]
  have hP : P ≤ 4 * D ^ 12 := by
    have h12 : 1 ≤ D ^ 12 := Nat.one_le_pow _ _ hDpos
    dsimp [P]
    omega
  have hsmall : 2 ^ 98 * D ^ 44 < 2 ^ (D ^ 2) := by
    have hfirst : 2 ^ 98 * D ^ 44 < D ^ 98 * D ^ 44 :=
      (Nat.mul_lt_mul_right (Nat.pow_pos hDpos)).2
        (Nat.pow_lt_pow_left (show 2 < D by omega) (by norm_num))
    have hDtwo : D < 2 ^ D := Nat.lt_two_pow_self
    have hD142 : D ^ 142 ≤ 2 ^ (142 * D) := by
      calc
        D ^ 142 ≤ (2 ^ D) ^ 142 := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (D * 142) := (pow_mul 2 D 142).symm
        _ = 2 ^ (142 * D) := by congr 1; omega
    have hExp : 142 * D < D ^ 2 := by nlinarith
    calc
      2 ^ 98 * D ^ 44 < D ^ 98 * D ^ 44 := hfirst
      _ = D ^ 142 := by ring
      _ ≤ 2 ^ (142 * D) := hD142
      _ < 2 ^ (D ^ 2) := Nat.pow_lt_pow_right (by omega) hExp
  have harith : 4 * D ^ 12 * (D ^ (D ^ 2) * (8 * D) ^ 32) <
      2 ^ (D ^ 2) * D ^ (D ^ 2) := by
    calc
      4 * D ^ 12 * (D ^ (D ^ 2) * (8 * D) ^ 32) =
          (2 ^ 98 * D ^ 44) * D ^ (D ^ 2) := by ring
      _ < 2 ^ (D ^ 2) * D ^ (D ^ 2) :=
        (Nat.mul_lt_mul_right (Nat.pow_pos hDpos)).2 hsmall
  have hbase : P * (E * B) < C := by
    calc
      P * (E * B) ≤ 4 * D ^ 12 * (E * B) := Nat.mul_le_mul_right _ hP
      _ < 2 ^ (D ^ 2) * D ^ (D ^ 2) := by dsimp [E, B]; exact harith
      _ = (2 * D) ^ (D ^ 2) := by rw [mul_pow]
      _ ≤ C := by dsimp [C]; exact Nat.pow_le_pow_left (by omega) _
  apply le_of_lt
  calc
    2 * D ^ (D ^ 10) * q ^ (32 * D ^ 8) * (D ^ 12 + 1) =
        P * (D ^ (D ^ 10) * q ^ (32 * D ^ 8)) := by dsimp [P]; ring
    _ = P * (E ^ k * q ^ (32 * D ^ 8)) := by rw [hDpow]
    _ ≤ P * (E ^ k * B ^ k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
    _ = P * (E * B) ^ k := by rw [mul_pow]
    _ ≤ (P * (E * B)) ^ k :=
      mul_pow_le_mul_pow_of_one_le (by dsimp [P]; omega) hk
    _ < C ^ k := Nat.pow_lt_pow_left hbase (by omega)
    _ = (2 * D + 1) ^ (D ^ 10) := by
      dsimp [C, k]
      rw [← pow_mul]
      congr 1
      ring

end

end KiwiLean.S0282
