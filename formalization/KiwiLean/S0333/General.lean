import KiwiLean.S0333.Family

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators Real

noncomputable section

open FinPath

abbrev generalR (k : ℕ) : ℝ := 2 ^ k

abbrev generalP (k : ℕ) : ℝ := 1 / (generalR k + 1)

abbrev generalRho (k : ℕ) : ℝ := 1 / generalR k

abbrev generalN (k K : ℕ) : ℕ := (2 ^ k) ^ (K - 3)

abbrev generalT (k K : ℕ) : ℕ := generalN k K + 1

instance (k K : ℕ) : NeZero (generalT k K) := ⟨by simp [generalT]⟩

abbrev generalC (k : ℕ) (η : ℝ) : ℝ := 1 / (2 * (generalR k) ^ 3 * (2 : ℝ) ^ η)

lemma generalR_two_le {k : ℕ} (hk : 1 ≤ k) : 2 ≤ generalR k := by
  have h := Nat.pow_le_pow_right (show 0 < 2 by omega) hk
  change (2 : ℝ) ≤ (2 : ℝ) ^ k
  exact_mod_cast (show 2 ^ 1 ≤ 2 ^ k by simpa using h)

lemma generalP_pos {k : ℕ} (_hk : 1 ≤ k) : 0 < generalP k := by
  dsimp [generalP]
  positivity

lemma generalP_le_one {k : ℕ} (hk : 1 ≤ k) : generalP k ≤ 1 := by
  have hr := generalR_two_le hk
  dsimp [generalP]
  apply (div_le_iff₀ (by linarith : 0 < generalR k + 1)).2
  linarith

lemma general_one_sub_P_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 1 - generalP k := by
  have hr := generalR_two_le hk
  have hdiv : 1 / (generalR k + 1) < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < generalR k + 1)).2
    linarith
  dsimp [generalP]
  linarith

lemma generalRho_eq {k : ℕ} (hk : 1 ≤ k) :
    generalRho k = generalP k / (1 - generalP k) := by
  have hr : 0 < generalR k := by linarith [generalR_two_le hk]
  dsimp [generalRho, generalP]
  field_simp [ne_of_gt hr]; ring

lemma generalN_mul_rho_pow {k K : ℕ} (hk : 1 ≤ k) (hK : 3 ≤ K) :
    (generalN k K : ℝ) * (generalRho k) ^ (K - 1) ≤ 1 / 4 := by
  have hr : 2 ≤ generalR k := generalR_two_le hk
  have hr0 : 0 < generalR k := by linarith
  rw [show K - 1 = (K - 3) + 2 by omega, pow_add]
  have hid : (generalN k K : ℝ) *
      ((generalRho k) ^ (K - 3) * (generalRho k) ^ 2) = 1 / (generalR k) ^ 2 := by
    dsimp [generalN, generalRho]
    push_cast
    simp only [one_div_pow]
    field_simp [ne_of_gt hr0]
  rw [hid]
  have hr2 : 4 ≤ (generalR k) ^ 2 := by nlinarith [sq_nonneg (generalR k - 2)]
  apply (div_le_iff₀ (by positivity : 0 < (generalR k) ^ 2)).2
  nlinarith

lemma general_expectation (k K : ℕ) [NeZero K] (hk : 1 ≤ k) (hK : 3 ≤ K) :
    3 * (generalT k K : ℝ) / 4 ≤
      expectedHitAge (stepMass (generalP k)) (fun s => s = none)
        (topRoot (T := generalT k K) (K := K) (by simp [generalT])) (generalT k K) := by
  have h := expectedHitAge_topRoot_succ_lower (K := K) (p := generalP k)
    (ρ := generalRho k) (generalP_pos hk).le (generalP_le_one hk)
    (ne_of_gt (general_one_sub_P_pos hk))
    (generalRho_eq hk) (by dsimp [generalRho]; positivity) (by omega)
    (generalN k K) (generalN_mul_rho_pow hk hK)
  simpa [generalT, Nat.cast_add, Nat.cast_one] using h

lemma general_card_le (k K : ℕ) (hk : 1 ≤ k) (hK : 3 ≤ K) :
    (Fintype.card (State (generalT k K) K) : ℝ) ≤ 2 * (2 * generalR k) ^ K := by
  let r : ℝ := generalR k
  let a : ℝ := r ^ (K - 3)
  let b : ℝ := 2 ^ K
  let s : ℝ := 2 * r
  have hr : 2 ≤ r := generalR_two_le hk
  have hr0 : 0 < r := by linarith
  have ha1 : 1 ≤ a := one_le_pow₀ (by linarith)
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hr2 : 4 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 2)]
  have hr3 : 2 ≤ r ^ 3 := by
    calc
      2 ≤ r := hr
      _ ≤ r * r ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hr2 hr0.le
        nlinarith
      _ = r ^ 3 := by ring
  have hsK : s ^ K = b * r ^ K := by dsimp [s, b]; rw [mul_pow]
  have hcard : (Fintype.card (State (generalT k K) K) : ℝ) = 1 + (a + 1) * (b - 1) := by
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by omega)
    rw [card_State]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [Nat.cast_sub hpow]
    simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [a, b, r, generalT, generalN]
  rw [hcard]
  calc
    1 + (a + 1) * (b - 1) ≤ 1 + (2 * a) * b := by gcongr <;> linarith
    _ ≤ s ^ K + s ^ K := by
      have h1 : 1 ≤ s ^ K := one_le_pow₀ (by dsimp [s]; linarith)
      have h2 : (2 * a) * b ≤ s ^ K := by
        rw [hsK, show K = (K - 3) + 3 by omega, pow_add]
        dsimp [a]
        calc
          2 * r ^ (K - 3) * b = (b * r ^ (K - 3)) * 2 := by ring
          _ ≤ (b * r ^ (K - 3)) * r ^ 3 := by
            apply mul_le_mul_of_nonneg_left hr3
            positivity
          _ = b * (r ^ (K - 3) * r ^ 3) := by ring
      linarith
    _ = 2 * s ^ K := by ring

lemma rpow_two_mul_pow (s : ℝ) (hs : 0 ≤ s) (K : ℕ) (η : ℝ) :
    (2 * s ^ K) ^ η = (2 : ℝ) ^ η * s ^ ((K : ℝ) * η) := by
  calc
    (2 * s ^ K) ^ η = (2 : ℝ) ^ η * (s ^ K) ^ η :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ η * (s ^ (K : ℝ)) ^ η := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ η * s ^ ((K : ℝ) * η) := by rw [Real.rpow_mul hs]

lemma general_exponent_le (k K : ℕ) (η : ℝ)
    (hη : ((k : ℝ) + 1) * η ≤ k) :
    (2 * generalR k) ^ ((K : ℝ) * η) ≤ (generalR k) ^ K := by
  let r : ℝ := generalR k
  let s : ℝ := 2 * r
  have hsdef : s = (2 : ℝ) ^ (k + 1) := by
    dsimp [s, r, generalR]
    rw [pow_add]
    norm_num
    ring
  have hsexp : s ^ ((K : ℝ) * η) =
      (2 : ℝ) ^ (((k : ℝ) + 1) * ((K : ℝ) * η)) := by
    rw [hsdef, ← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hrpow : r ^ K = (2 : ℝ) ^ ((k : ℝ) * (K : ℝ)) := by
    dsimp [r, generalR]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hK0 : 0 ≤ (K : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hη hK0
  have hexp : ((k : ℝ) + 1) * ((K : ℝ) * η) ≤ (k : ℝ) * (K : ℝ) := by
    convert hmul using 1
    ring
  change s ^ ((K : ℝ) * η) ≤ r ^ K
  rw [hsexp, hrpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

lemma general_card_rpow_le (k K : ℕ) (hk : 1 ≤ k) (hK : 3 ≤ K)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : ((k : ℝ) + 1) * η ≤ k) :
    (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
      (2 : ℝ) ^ η * (generalR k) ^ K := by
  calc
    (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
        (2 * (2 * generalR k) ^ K) ^ η :=
      Real.rpow_le_rpow (by positivity) (general_card_le k K hk hK) hη0
    _ = (2 : ℝ) ^ η * (2 * generalR k) ^ ((K : ℝ) * η) :=
      rpow_two_mul_pow (2 * generalR k) (by positivity) K η
    _ ≤ (2 : ℝ) ^ η * (generalR k) ^ K := by
      apply mul_le_mul_of_nonneg_left (general_exponent_le k K η hη)
      exact Real.rpow_nonneg (by norm_num) _

theorem s0333_general_counterexample_family (k K : ℕ) [NeZero K]
    (hk : 1 ≤ k) (hK : 3 ≤ K) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ((k : ℝ) + 1) * η ≤ k) :
    cutKappa (generalT k K) K (generalP k) ≤ 2 * (generalR k + 1) ∧
      generalC k η * (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
        expectedHitAge (stepMass (generalP k)) (fun s => s = none)
          (topRoot (T := generalT k K) (K := K) (by simp [generalT])) (generalT k K) := by
  have hr : 2 ≤ generalR k := generalR_two_le hk
  have hr0 : 0 < generalR k := by linarith
  constructor
  · have hcut := cutKappa_le_two_div (generalT k K) K
      (generalP_pos hk) (generalP_le_one hk)
    convert hcut using 1
    dsimp [generalP]
    field_simp [show generalR k + 1 ≠ 0 by positivity]
  · let a : ℝ := (generalR k) ^ (K - 3)
    have hNpow := general_card_rpow_le k K hk hK η hη0 hη
    have hC0 : 0 ≤ generalC k η := by dsimp [generalC]; positivity
    have hmul := mul_le_mul_of_nonneg_left hNpow hC0
    have hpow : (generalR k) ^ K = a * (generalR k) ^ 3 := by
      calc
        (generalR k) ^ K = (generalR k) ^ ((K - 3) + 3) := by congr 1; omega
        _ = (generalR k) ^ (K - 3) * (generalR k) ^ 3 := pow_add _ _ _
        _ = a * (generalR k) ^ 3 := by rfl
    have hcanonical : generalC k η * ((2 : ℝ) ^ η * (generalR k) ^ K) = a / 2 := by
      rw [hpow]
      dsimp [generalC]
      have h2pos : 0 < (2 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) _
      field_simp [ne_of_gt hr0, ne_of_gt h2pos]
    calc
      generalC k η * (Fintype.card (State (generalT k K) K) : ℝ) ^ η
          ≤ generalC k η * ((2 : ℝ) ^ η * (generalR k) ^ K) := hmul
      _ = a / 2 := hcanonical
      _ ≤ 3 * (generalT k K : ℝ) / 4 := by
        have ha0 : 0 ≤ a := by positivity
        dsimp [generalT]
        push_cast
        change a / 2 ≤ 3 * (a + 1) / 4
        linarith
      _ ≤ expectedHitAge (stepMass (generalP k)) (fun s => s = none)
          (topRoot (T := generalT k K) (K := K) (by simp [generalT])) (generalT k K) :=
        general_expectation k K hk hK

lemma exists_general_exponent {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k : ℝ) + 1) * η ≤ k := by
  have hden : 0 < 1 - η := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (η / (1 - η))
  have hratio0 : 0 ≤ η / (1 - η) := div_nonneg hη0 hden.le
  have hkposR : 0 < (k : ℝ) := lt_of_le_of_lt hratio0 hk
  have hkpos : 0 < k := by exact_mod_cast hkposR
  have hmul : η < (k : ℝ) * (1 - η) := (div_lt_iff₀ hden).mp hk
  refine ⟨k, by omega, ?_⟩
  nlinarith

lemma generalN_le_card (k K : ℕ) (hK : 3 ≤ K) :
    generalN k K ≤ Fintype.card (State (generalT k K) K) := by
  rw [card_State]
  dsimp [generalT]
  calc
    generalN k K ≤ generalN k K + 1 := by omega
    _ = (generalN k K + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (generalN k K + 1) * (2 ^ K - 1) :=
      Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.one_lt_two_pow (by omega)))
    _ ≤ 1 + (generalN k K + 1) * (2 ^ K - 1) := by omega

lemma exists_large_general_family (k : ℕ) (hk : 1 ≤ k) (B : ℕ) :
    ∃ K ≥ 3, B < Fintype.card (State (generalT k K) K) := by
  let K := B + 3
  have hbase : 2 ≤ 2 ^ k := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by omega) hk
    simpa using h
  have hpow : B < (2 ^ k) ^ B :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n := B)) (Nat.pow_le_pow_left hbase B)
  have hKB : K - 3 = B := by dsimp [K]; omega
  have hhalf : generalN k K = (2 ^ k) ^ B := by dsimp [generalN]; rw [hKB]
  have hle := generalN_le_card k K (by dsimp [K]; omega)
  rw [hhalf] at hle
  exact ⟨K, by dsimp [K]; omega, lt_of_lt_of_le hpow hle⟩

theorem s0333_every_eta_family {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k : ℝ) + 1) * η ≤ k ∧
      cutKappa (generalT k K) K (generalP k) ≤ 2 * (generalR k + 1) ∧
      generalC k η * (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
        expectedHitAge (stepMass (generalP k)) (fun s => s = none)
          (topRoot (T := generalT k K) (K := K) (by simp [generalT])) (generalT k K) := by
  obtain ⟨k, hk, hη⟩ := exists_general_exponent hη0 hη1
  exact ⟨k, hk, hη, s0333_general_counterexample_family k K hk hK η hη0 hη⟩

end

end KiwiLean.S0333
