import KiwiLean.R200.Restricted
import Mathlib.NumberTheory.Bertrand

namespace KiwiLean.R200

open KiwiLean.R209

theorem cubeRoot_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hx]
  norm_num

theorem exists_prime_cube_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ^ 3 ∧ (p : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  let m : ℕ := max 2 ⌈r⌉₊
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ n by omega)
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    exact Real.one_le_rpow hn1 (by norm_num)
  have hm2 : 2 ≤ m := by simp only [m]; exact le_max_left _ _
  have hceil : (⌈r⌉₊ : ℝ) ≤ 2 * r := by
    have hlt := Nat.ceil_lt_add_one hr0
    linarith
  have hmreal : (m : ℝ) ≤ 2 * r := by
    simp only [m, Nat.cast_max]
    apply max_le
    · norm_num
      linarith
    · exact hceil
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hrm : r ≤ (m : ℝ) := by
    have hceilr : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have hmax : ⌈r⌉₊ ≤ m := by simp only [m]; exact le_max_right _ _
    exact hceilr.trans ((Nat.cast_le (α := ℝ)).mpr hmax)
  have hrcube : r ^ 3 = (n : ℝ) := by
    simpa only [r] using cubeRoot_cubed (show 0 ≤ (n : ℝ) by positivity)
  have hnpReal : (n : ℝ) ≤ (p : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ hr0 hrm 3
    have hmpReal : (m : ℝ) ≤ (p : ℝ) := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt hmp)
    have hpow' := pow_le_pow_left₀ (show 0 ≤ (m : ℝ) by positivity) hmpReal 3
    rw [hrcube] at hpow
    exact hpow.trans hpow'
  have hp2Real : (p : ℝ) ≤ 2 * (m : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hp2
  refine ⟨p, hp, ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_pow] using hnpReal
  · dsimp only [r] at hmreal ⊢
    linarith

noncomputable def embeddingFinOfCardLe {α : Type*} [Fintype α] {n : ℕ}
    (h : n ≤ Fintype.card α) : Fin n ↪ α := by
  classical
  let hex : ∃ t : Finset α, t ⊆ Finset.univ ∧ t.card = n :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (by simpa using h)
  let t : Finset α := Classical.choose hex
  have ht : t.card = n := (Classical.choose_spec hex).2
  exact (t.equivFinOfCardEq ht).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem exists_law_bounds_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ : FinLaw (Order n),
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) ∧
      pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) ≤
        272 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨p, hp, hnp, hpbound⟩ := exists_prime_cube_ge hn
  let _ : Fact p.Prime := ⟨hp⟩
  let emb : Fin n ↪ Letter (ZMod p) := embeddingFinOfCardLe (by simpa only [card_letter] using hnp)
  let μ : FinLaw (Order n) := restrictedLaw emb
  refine ⟨μ, cubeRoot_card_le_pairExpectation_restrictedLaw emb, ?_⟩
  calc
    pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) ≤ 68 * (p : ℝ) :=
      pairExpectation_restrictedLaw_le emb
    _ ≤ 272 * (n : ℝ) ^ (1 / 3 : ℝ) := by linarith

theorem exists_law_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ μ : FinLaw (Order n),
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) ∧
      pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) ≤
        272 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  by_cases h : n = 1
  · subst n
    let μ : FinLaw (Order 1) := uniformLaw (Order 1)
    refine ⟨μ, ?_, ?_⟩
    · have hlower := cubeRoot_card_le_pairExpectation (p := 1) μ
      simpa using hlower
    · have hpoint : ∀ a b : Order 1, (commonOrderLength a b : ℝ) ≤ 1 := by
        intro a b
        simpa only [orderLCS, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (orderLCS_le a b)
      have hupper := pairExpectation_mono μ hpoint
      rw [pairExpectation_const] at hupper
      apply hupper.trans
      norm_num
  · exact exists_law_bounds_of_two_le (by omega)

end KiwiLean.R200
