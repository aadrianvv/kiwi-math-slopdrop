module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed dyadic tent derivatives

A scale of half-width a grid cells has slopes ±2δ on each successive
half-block. The signs of distinct tents are completely arbitrary. A coarser
dyadic slope is constant across a complete finer tent, so its contribution
to the mixed product cancels exactly. -/

@[expose] public section

namespace KiwiLean.P5a
open Finset

/-- The sign for tent number b at scale j is σ j b. -/
abbrev TentSigns := ℕ → ℕ → Bool

/-- Slope of a single tent on the first half of block b. -/
noncomputable def tentRise (δ : ℝ) (s : ℕ → Bool) (b : ℕ) : ℝ :=
  if s b then 2 * δ else -(2 * δ)

/-- Slope on grid cell i of the entire row of signed tents of half-width a. -/
noncomputable def tentSlope (δ : ℝ) (s : ℕ → Bool) (a i : ℕ) : ℝ :=
  let q := i / a
  if q % 2 = 0 then tentRise δ s (q / 2) else -tentRise δ s (q / 2)

variable {δ : ℝ} {a b i k : ℕ}

theorem tentSlope_first (δ : ℝ) (s : ℕ → Bool) (b : ℕ) (hi : i < a) :
    tentSlope δ s a (b * (2 * a) + i) = tentRise δ s b := by
  have ha : 0 < a := Nat.zero_lt_of_lt hi
  have h : (b * (2 * a) + i) / a = 2 * b := by
    rw [show b * (2 * a) = a * (2 * b) by ring, Nat.mul_add_div ha, Nat.div_eq_of_lt hi,
      Nat.add_zero]
  simp [tentSlope, h]

theorem tentSlope_second (δ : ℝ) (s : ℕ → Bool) (b : ℕ) (hi : i < a) :
    tentSlope δ s a (b * (2 * a) + (a + i)) = -tentRise δ s b := by
  have ha : 0 < a := Nat.zero_lt_of_lt hi
  have h : (b * (2 * a) + (a + i)) / a = 2 * b + 1 := by
    rw [show b * (2 * a) + (a + i) = a * (2 * b + 1) + i by ring, Nat.mul_add_div ha,
      Nat.div_eq_of_lt hi, Nat.add_zero]
  simp [tentSlope, h, show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]

theorem tentSlope_sq (δ : ℝ) (s : ℕ → Bool) (a i : ℕ) :
    (tentSlope δ s a i) ^ 2 = 4 * δ ^ 2 := by
  unfold tentSlope tentRise
  dsimp
  split <;> split <;> ring

theorem tentSlope_abs (hδ : 0 ≤ δ) (s : ℕ → Bool) (a i : ℕ) :
    |tentSlope δ s a i| = 2 * δ := by
  unfold tentSlope tentRise
  dsimp
  split <;> split <;> simp [abs_of_nonneg hδ]

/-- A slope at the coarser scale is constant on a block of size a dividing b. -/
theorem tentSlope_constant (δ : ℝ) (s : ℕ → Bool) (hab : a ∣ b)
    {u v : ℕ} (h : u / a = v / a) : tentSlope δ s b u = tentSlope δ s b v := by
  obtain ⟨d, rfl⟩ := hab
  simp only [tentSlope, ← Nat.div_div_eq_div_mul, h]

/-- Test a signed row against any function constant on its whole blocks. -/
theorem tentSlope_cancel (δ : ℝ) (s : ℕ → Bool) (hk : 2 * a ∣ k) (f : ℕ → ℝ)
    (hf : ∀ u v, u / (2 * a) = v / (2 * a) → f u = f v) :
    ∑ i ∈ range k, f i * tentSlope δ s a i = 0 := by
  obtain ⟨n, rfl⟩ := hk
  rw [Nat.mul_comm (2 * a)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, zero_add]
    conv_lhs => arg 1; rw [two_mul]
    rw [sum_range_add, ← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have h₂ : 0 < 2 * a := by omega
    have heq : (n * (2 * a) + i) / (2 * a) = (n * (2 * a) + (a + i)) / (2 * a) := by
      rw [Nat.mul_comm n, Nat.mul_add_div h₂, Nat.mul_add_div h₂,
        Nat.div_eq_of_lt (show i < 2 * a by omega), Nat.div_eq_of_lt (show a + i < 2 * a by omega)]
    rw [tentSlope_first δ s n hi', tentSlope_second δ s n hi', hf _ _ heq]
    ring

theorem tentSlope_sum (δ : ℝ) (s : ℕ → Bool) (hk : 2 * a ∣ k) :
    ∑ i ∈ range k, tentSlope δ s a i = 0 := by
  simpa using tentSlope_cancel δ s hk (fun _ => 1) (fun _ _ _ => rfl)

/-- Pairwise orthogonality whenever the coarse half-width is a multiple
of the fine width and the fine blocks partition the grid. -/
theorem tentSlope_orthogonal (δ : ℝ) (s t : ℕ → Bool) (hab : 2 * a ∣ b)
    (hk : 2 * a ∣ k) :
    ∑ i ∈ range k, tentSlope δ s b i * tentSlope δ t a i = 0 :=
  tentSlope_cancel δ t hk _ fun _ _ h => tentSlope_constant δ s hab h

/-- The half-width of a tent at scale u = 16⁻ʲ, measured in grid cells. -/
def tentHalf (k j : ℕ) : ℕ := k / (2 * 16 ^ j)

/-- Every breakpoint of the first h rounds lies on the grid. -/
def TentGrid (k h : ℕ) : Prop := ∀ j < h, 2 * 16 ^ j ∣ k

variable {h j l : ℕ}

/-- On a power-of-two grid it suffices that each half-block has at least one cell. -/
theorem tentGrid_of_pow_two {r : ℕ} (hsize : ∀ j < h, 2 * 16 ^ j ≤ 2 ^ r) :
    TentGrid (2 ^ r) h := by
  intro j hj
  have he : 2 * 16 ^ j = 2 ^ (4 * j + 1) := by
    rw [pow_succ', pow_mul]
    norm_num
  rw [he]
  apply Nat.pow_dvd_pow
  rw [← Nat.pow_le_pow_iff_right (show 1 < 2 by decide), ← he]
  exact hsize j hj

theorem TentGrid.width (hg : TentGrid k h) (hj : j < h) :
    2 * tentHalf k j * 16 ^ j = k := by
  unfold tentHalf
  rw [show ∀ x : ℕ, 2 * x * 16 ^ j = (2 * 16 ^ j) * x from fun _ => by ring]
  exact Nat.mul_div_cancel' (hg j hj)

theorem TentGrid.partition (hg : TentGrid k h) (hj : j < h) :
    2 * tentHalf k j ∣ k := ⟨16 ^ j, (hg.width hj).symm⟩

theorem TentGrid.nested (hg : TentGrid k h) (hjl : j < l) (hl : l < h) :
    2 * tentHalf k l ∣ tentHalf k j := by
  obtain ⟨n, hn⟩ : 2 * 16 ^ j ∣ 16 ^ l := by
    apply dvd_trans _ (Nat.pow_dvd_pow 16 hjl)
    rw [pow_succ']
    exact ⟨8, by ring⟩
  refine ⟨n, Nat.mul_left_cancel (show 0 < 2 * 16 ^ j by positivity) ?_⟩
  calc
    _ = k := Nat.mul_div_cancel' (hg j (hjl.trans hl))
    _ = 2 * tentHalf k l * 16 ^ l := (hg.width hl).symm
    _ = _ := by rw [hn]; ring

/-- Change in slope relative to the baseline slope -1. -/
noncomputable def tentDeviation (k h : ℕ) (δ : ℝ) (σ : TentSigns) (i : ℕ) : ℝ :=
  ∑ j ∈ range h, tentSlope δ (σ j) (tentHalf k j) i

theorem tentDeviation_abs (hδ : 0 ≤ δ) (k h : ℕ) (σ : TentSigns) (i : ℕ) :
    |tentDeviation k h δ σ i| ≤ 2 * δ * h := by
  unfold tentDeviation
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp only [tentSlope_abs hδ, sum_const, card_range, nsmul_eq_mul]
  exact (mul_comm _ _).le

theorem tentDeviation_sum (hg : TentGrid k h) (δ : ℝ) (σ : TentSigns) :
    ∑ i ∈ range k, tentDeviation k h δ σ i = 0 := by
  unfold tentDeviation
  rw [sum_comm]
  exact sum_eq_zero fun j hj => tentSlope_sum _ _ (hg.partition (mem_range.mp hj))

theorem tentDeviation_orthogonal (hg : TentGrid k (h + 1)) (δ : ℝ) (σ : TentSigns) :
    ∑ i ∈ range k, tentDeviation k h δ σ i * tentSlope δ (σ h) (tentHalf k h) i = 0 := by
  unfold tentDeviation
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun j hj => tentSlope_orthogonal _ _ _
    (hg.nested (mem_range.mp hj) (Nat.lt_succ_self h)) (hg.partition (Nat.lt_succ_self h))

/-- Discrete orthogonality identity, in unnormalized form. -/
theorem tentDeviation_energy (hg : TentGrid k h) (δ : ℝ) (σ : TentSigns) :
    ∑ i ∈ range k, (tentDeviation k h δ σ i) ^ 2 = k * (4 * δ ^ 2 * h) := by
  induction h with
  | zero => simp [tentDeviation]
  | succ h ih =>
    have hg' : TentGrid k h := fun j hj => hg j (by omega)
    have he (i : ℕ) : tentDeviation k (h + 1) δ σ i =
        tentDeviation k h δ σ i + tentSlope δ (σ h) (tentHalf k h) i := sum_range_succ _ _
    simp_rw [he, add_sq, tentSlope_sq, mul_assoc (2 : ℝ)]
    rw [sum_add_distrib, sum_add_distrib, ih hg', ← mul_sum, tentDeviation_orthogonal hg,
      sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    ring

end KiwiLean.P5a
