import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace KiwiP3a

/-- At a nontorsion anchor the rational exponent of a sampled point is unique. -/
theorem radical_exponent_unique {M : Type*} [Monoid M] {a x : M}
    (ha : Function.Injective (fun n : ℕ => a ^ n))
    {m n p q : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h₁ : x ^ m = a ^ n) (h₂ : x ^ p = a ^ q) :
    (n : ℚ) / m = (q : ℚ) / p := by
  have he : n * p = q * m := ha (by
    calc
      a ^ (n * p) = (x ^ m) ^ p := by rw [pow_mul, h₁]
      _ = (x ^ p) ^ m := by rw [← pow_mul, mul_comm m p, pow_mul]
      _ = a ^ (q * m) := by rw [h₂, ← pow_mul])
  exact (div_eq_div_iff (by exact_mod_cast hm.ne') (by exact_mod_cast hp.ne')).2
    (by exact_mod_cast he)

/-- A finite root set admits a uniform upper bound for any rational power that hits it. -/
theorem finite_radical_exponent_bound {M : Type*} [Monoid M] {a : M}
    (ha : Function.Injective (fun n : ℕ => a ^ n)) (S : Finset M) :
    ∃ B : ℚ, ∀ x ∈ S, ∀ m n : ℕ, 0 < m → x ^ m = a ^ n → (n : ℚ) / m ≤ B := by
  classical
  let Has (x : M) := ∃ m n : ℕ, 0 < m ∧ x ^ m = a ^ n
  let f : M → ℚ := fun x => if h : Has x then
    (((Classical.choose (Classical.choose_spec h) : ℕ) : ℚ) / (Classical.choose h : ℕ))
    else 0
  refine ⟨(S.image f ∪ {0}).max' (by simp), ?_⟩
  intro x hx m n hm h
  have hw : Has x := ⟨m, n, hm, h⟩
  have hspec := Classical.choose_spec (Classical.choose_spec hw)
  have heq : (n : ℚ) / m = f x := by
    dsimp [f]
    rw [dite_eq_left hw]
    exact radical_exponent_unique ha hm hspec.1 h hspec.2
  rw [heq]
  exact Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hx))

/-- The selected root at depth j has exponent given by the accumulated weight ratios. -/
theorem root_chain_power {M : Type*} [Monoid M] {a : M} {k : ℕ} (x : ℕ → M)
    (w : ℕ → ℕ) (h₀ : x 0 ^ k = a) (hs : ∀ j, x (j + 1) ^ k = x j ^ w j) :
    ∀ j, x j ^ (k ^ (j + 1)) = a ^ (∏ i ∈ Finset.range j, w i) := by
  intro j
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    rw [Finset.prod_range_succ, pow_mul, ← ih, ← pow_mul, mul_comm _ (w j), pow_mul,
      pow_succ' k (j+1), pow_mul, hs]

/-- Every path in the nontorsion recurrence misses the finite root set after
one common depth, regardless of radical choices or selected larger weights. -/
theorem root_chains_eventually_avoid {M : Type*} [Monoid M] {a : M}
    (ha : Function.Injective (fun n : ℕ => a ^ n)) (S : Finset M)
    {k : ℕ} (hk : 0 < k) :
    ∃ J : ℕ, ∀ (x : ℕ → M) (w : ℕ → ℕ),
      x 0 ^ k = a → (∀ j, x (j + 1) ^ k = x j ^ w j) →
      (∀ j, k < w j) → ∀ j, J ≤ j → x j ∉ S := by
  obtain ⟨B,hB⟩ := finite_radical_exponent_bound ha S
  obtain ⟨J,hJ⟩ := exists_nat_gt ((k : ℚ)^2 * B)
  refine ⟨J, ?_⟩
  intro x w h0 hs hw j hj hmem
  have hrat : ∀ j : ℕ,
      1 + (j : ℚ) / k ≤ ((∏ i ∈ Finset.range j, w i : ℕ) : ℚ) / (k : ℚ)^j := by
    intro j
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, mul_div_mul_comm]
      have hfactor : 1 + 1 / (k : ℚ) ≤ (w j : ℚ) / k := by
        apply (le_div_iff₀ hkq).2
        have hwl : (k : ℚ) + 1 ≤ w j := by exact_mod_cast (hw j)
        calc
          (1 + 1 / (k : ℚ)) * k = k + 1 := by field_simp
          _ ≤ w j := hwl
      have hmul := mul_le_mul ih hfactor (by positivity : 0 ≤ 1 + (1 : ℚ) / k)
        (by positivity : 0 ≤ ((∏ i ∈ Finset.range j, w i : ℕ) : ℚ) / (k : ℚ)^j)
      have hstep : 1 + ((j : ℚ) + 1) / k ≤
          (1 + (j : ℚ) / k) * (1 + 1 / k) := by
        rw [add_div, add_mul, one_mul, mul_add, mul_one]
        have hn : 0 ≤ ((j : ℚ) / k) * (1 / k) := by positivity
        linarith
      exact hstep.trans hmul
  have hup := hB _ hmem _ _ (pow_pos hk _) (root_chain_power x w h0 hs j)
  push_cast at hup
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hmid : 1 + (j : ℚ) / k ≤ B * k := by
    apply (hrat j).trans
    apply (div_le_iff₀ hkq).mp
    simpa only [div_div, ← pow_succ, Nat.cast_prod] using hup
  have hlast := (div_le_iff₀ hkq).mp (show (j : ℚ) / k ≤ B * k by linarith)
  have hjq : (J : ℚ) ≤ j := by exact_mod_cast hj
  have he : B * (k : ℚ) * k = (k : ℚ)^2 * B := by ring
  linarith

#print axioms root_chains_eventually_avoid
end KiwiP3a
