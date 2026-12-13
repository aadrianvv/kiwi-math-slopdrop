import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Dyadic approximations on the entire real line. -/
namespace KiwiLean.P4b.Dyadic
open Filter Set
open scoped Topology
noncomputable section

def point (n : ℕ) (k : ℤ) := (k:ℝ) / 2^n

def cell (n : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^n*x⌋

def grid (n : ℕ) (x : ℝ) : ℝ := point n (cell n x)

def zone (K n : ℕ) : Finset ℤ := Finset.Icc (-((K:ℤ)*2^n)) ((K:ℤ)*2^n)

lemma zone_card (K n : ℕ) : ((zone K n).card:ℝ) ≤ (2*K+1:ℝ) * 2^n := by
  have hp : (1:ℤ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have he : (((zone K n).card:ℕ):ℤ) = ((K:ℤ)*2^n) + 1 - -((K:ℤ)*2^n) := by
    rw [zone,Int.card_Icc,Int.toNat_of_nonneg]
    · have h : (0:ℤ) ≤ (K:ℤ)*2^n := by positivity
      omega
  have hh : (((zone K n).card:ℕ):ℤ) ≤ (2*K+1:ℤ)*2^n := by rw [he]; linarith
  exact_mod_cast hh

lemma zone_cell {x : ℝ} {K : ℕ} (h : |x| ≤ K) (n : ℕ) : cell n x ∈ zone K n := by
  rw [zone,Finset.mem_Icc,cell]
  have hp : 0 ≤ (2:ℝ)^n := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl hp]
  · apply (Int.cast_le (R := ℝ)).mp
    refine (Int.floor_le _).trans ?_
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu hp]

lemma cell_step (n : ℕ) (x : ℝ) :
    cell (n+1) x = 2 * cell n x ∨ cell (n+1) x = 2 * cell n x + 1 := by
  let y := (2:ℝ)^n*x
  have hh : cell (n+1) x = ⌊2*y⌋ := by simp only [cell,y,pow_succ]; congr 1; ring
  have h₁ : 2*⌊y⌋ ≤ ⌊2*y⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le y]
  have h₂ : ⌊2*y⌋ < 2*⌊y⌋+2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one y]
  rw [hh]
  change ⌊2*y⌋ = 2*⌊y⌋ ∨ ⌊2*y⌋ = 2*⌊y⌋+1
  omega

lemma point_step (n : ℕ) (k : ℤ) : point (n+1) (2*k) = point n k := by
  simp only [point,Int.cast_mul,Int.cast_ofNat,pow_succ]
  field_simp

lemma point_gap (n : ℕ) (k : ℤ) : |point n (k+1)-point n k| = ((2:ℝ)^n)⁻¹ := by
  simp only [point,Int.cast_add,Int.cast_one,← sub_div,add_sub_cancel_left,one_div,
    abs_of_pos (show (0:ℝ) < (2^n)⁻¹ by positivity)]

lemma grid_limit (x : ℝ) : Tendsto (fun n ↦ grid n x) atTop (𝓝 x) := by
  have ht := (tendsto_const_nhds (x := x)).sub
    (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)))
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    change x - ((2:ℝ)^n)⁻¹ ≤ (⌊(2:ℝ)^n*x⌋:ℝ) / 2^n
    rw [le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
    linarith [Int.lt_floor_add_one ((2:ℝ)^n*x)]
  · intro n
    change (⌊(2:ℝ)^n*x⌋:ℝ) / 2^n ≤ x
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact Int.floor_le _

lemma cell_near {x y : ℝ} {n : ℕ} (h : dist x y < ((2:ℝ)^n)⁻¹) :
    cell n x ≤ cell n y + 1 := by
  have h1 : (2:ℝ)^n * x < (2:ℝ)^n * y + 1 := by
    rw [Real.dist_eq,← one_div,lt_div_iff₀ (by positivity)] at h
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (x-y))
      (show 0 ≤ (2:ℝ)^n by positivity),h]
  rw [cell,cell,← Int.floor_add_one]
  exact Int.floor_mono h1.le

end
end KiwiLean.P4b.Dyadic
