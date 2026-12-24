module

public import KiwiLean.P5a.UpperTree
public import KiwiLean.P5a.PolicyCodeBudget
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Coding rounded density differences

Record any selected collection of non-root nodes. Rounding costs one
per selected node in the two-thirds moment. The remaining contribution
is summed over the whole tree and controlled by the geometric loss history.
-/

@[expose] public section

namespace KiwiLean.P5a.DensityCode

open Finset Real
open scoped BigOperators

abbrev Selection := (j : ℕ) → Finset (ClockNode (j + 1))

/-- Child density minus parent density, in rounded units of `ρ^(2/3)`. -/
noncomputable def delta (ρ : ℝ) (D : ClockTree) (j : ℕ) (p : ClockNode (j + 1)) : ℤ :=
  ⌊D (j + 1) p / ρ ^ (2 / 3 : ℝ)⌋ - ⌊D j (clockParent p) / ρ ^ (2 / 3 : ℝ)⌋

noncomputable def moment (x : ℤ) : ℝ := (x.natAbs : ℝ) ^ (2 / 3 : ℝ)

variable {ρ : ℝ} {D : ClockTree}

theorem moment_floor (x y : ℝ) :
    moment (⌊x⌋ - ⌊y⌋) ≤ 1 + |x - y| ^ (2 / 3 : ℝ) := by
  have h : ((⌊x⌋ - ⌊y⌋).natAbs : ℝ) ≤ 1 + |x - y| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, abs_sub_le_iff]
    have hx := le_abs_self (x - y)
    have hy := neg_le_abs (x - y)
    constructor <;> linarith [Int.floor_le x, Int.floor_le y,
      Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  refine (Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans ?_
  simpa only [Real.one_rpow] using Real.rpow_add_le_add_rpow zero_le_one (abs_nonneg (x-y))
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)

private theorem cube_root_step {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a ≤ 2 * b) :
    a ^ (1 / 3 : ℝ) ≤ 3 / 2 * b ^ (1 / 3 : ℝ) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0),
    mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans ha),
    ← Real.rpow_mul_natCast (zero_le_one.trans hb),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  linarith

theorem factor_ge_one (hρ : 0 < ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (m : ℕ) :
    1 ≤ codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m :=
  le_add_of_nonneg_right (div_nonneg
    (lossHistory_nonneg fun j _ => (levelLoss_bounds hρ hD hm j).1) (by positivity))

/-- Going back one level costs a factor of at most 3/2 in the cube root
of the coding factor, while the number of nodes halves. -/
theorem factor_step (hρ : 0 < ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (m : ℕ) :
    (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m) ^ (1 / 3 : ℝ) ≤
      3 / 2 * (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) (m+1)) ^ (1 / 3 : ℝ) := by
  apply cube_root_step (factor_ge_one hρ hD hm _) (factor_ge_one hρ hD hm _)
  have hw : 0 ≤ lossHistory (levelLoss ρ D) (m+1) :=
    lossHistory_nonneg fun j _ => (levelLoss_bounds hρ hD hm j).1
  have hs : 1 / 2 ≤ √(1 / 2) := le_sqrt_of_sq_le (by norm_num)
  have hh : lossHistory (levelLoss ρ D) (m+1) ≤ 2 * lossHistory (levelLoss ρ D) (m+2) := by
    rw [lossHistory_succ _ (m+1)]
    linarith only [mul_le_mul_of_nonneg_right hs hw, (levelLoss_bounds hρ hD hm (m+1)).1]
  have hb := div_le_div_of_nonneg_right hh (show 0 ≤ ρ ^ (1 / 3 : ℝ) by positivity)
  unfold codingFactor
  rw [mul_div_assoc] at hb
  linarith only [hb]

theorem level_moment (hρ : 0 < ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (j : ℕ) (S : Finset (ClockNode (j+1))) :
    (∑ p ∈ S, moment (delta ρ D j p)) ≤ S.card + 12 * (2 : ℝ)^j *
      (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) j) ^ (1 / 3 : ℝ) := by
  let R := ρ ^ (2 / 3 : ℝ)
  let K := ρ ^ (1 / 3 : ℝ)
  let E := levelLoss ρ D
  let A := codingFactor K E j
  let f (p : ClockNode (j+1)) := (|D (j+1) p - D j (clockParent p)| / R) ^ (2 / 3 : ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hk : 0 < K := by unfold K; positivity
  have he : 0 ≤ E (j+1) := (levelLoss_bounds hρ hD hm j).1
  have hloss : E (j+1) / K ≤ A := by
    have hl : 0 ≤ lossHistory E j :=
      lossHistory_nonneg fun i _ => (levelLoss_bounds hρ hD hm i).1
    unfold A codingFactor
    rw [lossHistory_succ]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg (sqrt_nonneg _) hl)) hk.le).trans (le_add_of_nonneg_left zero_le_one)
  have hconst : (3 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 6 := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by norm_num)
  have hmean : (𝔼 p, f p) ≤ 6 * A ^ (1 / 3 : ℝ) := by
    refine (level_imbalance hρ hD hm j).trans ?_
    exact mul_le_mul hconst (Real.rpow_le_rpow (div_nonneg he hk.le) hloss (by norm_num))
      (Real.rpow_nonneg (div_nonneg he hk.le) _) (by norm_num)
  have hc : ((univ : Finset (ClockNode (j+1))).card : ℝ) = (2 : ℝ)^(j+1) := by
    unfold ClockNode
    rw [card_univ, Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [expect_eq_sum_div_card, hc, div_le_iff₀ (by positivity)] at hmean
  calc
    _ ≤ ∑ p ∈ S, (1 + f p) := by
      refine sum_le_sum fun p _ => ?_
      have h := moment_floor (D (j+1) p / R) (D j (clockParent p) / R)
      rw [div_sub_div_same, abs_div, abs_of_pos hr] at h
      exact h
    _ = S.card + ∑ p ∈ S, f p := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ S.card + ∑ p, f p := add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold f; positivity))
    _ ≤ _ := by
      change (S.card : ℝ) + ∑ p, f p ≤ S.card + 12 * (2 : ℝ)^j * A ^ (1 / 3 : ℝ)
      rw [pow_succ] at hmean
      linarith only [hmean]

/-- The geometric series costs a factor of four. No lower bound on the
size of the selected sets is needed here. -/
theorem sum_moment (hρ : 0 < ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (S : Selection) (m : ℕ) :
    (∑ j ∈ range (m+1), ∑ p ∈ S j, moment (delta ρ D j p)) ≤
      (∑ j ∈ range (m+1), ((S j).card : ℝ)) + 48 * (2 : ℝ)^m *
        (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m) ^ (1 / 3 : ℝ) := by
  induction m with
  | zero =>
    rw [sum_range_one, sum_range_one, pow_zero]
    have h := level_moment hρ hD hm 0 (S 0)
    rw [pow_zero] at h
    linarith only [h, Real.rpow_nonneg (zero_le_one.trans (factor_ge_one hρ hD hm 0))
      (1 / 3 : ℝ)]
  | succ m ih =>
    have h := level_moment hρ hD hm (m+1) (S (m+1))
    rw [sum_range_succ, sum_range_succ _ (m+1), pow_succ]
    rw [pow_succ] at h
    linarith only [ih, h, mul_le_mul_of_nonneg_left (factor_step hρ hD hm m)
      (show 0 ≤ (2 : ℝ)^m by positivity)]

/-- A fixed enumeration of the selected edges of the tree. -/
noncomputable def edges (S : Selection) (m : ℕ) : Finset (Σ j, ClockNode (j+1)) :=
  (range (m+1)).sigma S

/-- Signed density records in an order determined by the selection alone. -/
noncomputable def record (ρ : ℝ) (D : ClockTree) (S : Selection) (m : ℕ) : List ℤ :=
  (edges S m).toList.map fun e => delta ρ D e.1 e.2

@[simp] theorem record_length (ρ : ℝ) (D : ClockTree) (S : Selection) (m : ℕ) :
    (record ρ D S m).length = ∑ j ∈ range (m+1), (S j).card := by
  rw [record, List.length_map, length_toList, edges, card_sigma]

theorem record_moment (hρ : 0 < ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (S : Selection) (m : ℕ) :
    ((record ρ D S m).map moment).sum ≤
      (record ρ D S m).length + 48 * (2 : ℝ)^m *
        (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m) ^ (1 / 3 : ℝ) := by
  rw [record_length, Nat.cast_sum, record, List.map_map, sum_map_toList, edges, sum_sigma]
  exact sum_moment hρ hD hm S m

/-- At fixed selection, no two different collections of signed differences
produce the same binary code. -/
theorem delta_eq_of_code_eq {D' : ClockTree} {S : Selection} {m : ℕ}
    (he : PolicyCode.encodeSigned (record ρ D S m) =
      PolicyCode.encodeSigned (record ρ D' S m)) {j : ℕ} (hj : j ≤ m)
    {p : ClockNode (j+1)} (hp : p ∈ S j) : delta ρ D j p = delta ρ D' j p := by
  have hl := PolicyCode.encodeSigned_injective he
  unfold record at hl
  exact List.map_inj_left.mp hl ⟨j,p⟩
    (mem_toList.mpr (mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), hp⟩))

/-- For a selection containing all its ancestors, the code and the rounded
root density determine every rounded density recorded below it. -/
theorem rounded_eq_of_code_eq {D' : ClockTree} {S : Selection} {m : ℕ}
    (he : PolicyCode.encodeSigned (record ρ D S m) =
      PolicyCode.encodeSigned (record ρ D' S m))
    (hroot : ∀ p, ⌊D 0 p / ρ ^ (2 / 3 : ℝ)⌋ = ⌊D' 0 p / ρ ^ (2 / 3 : ℝ)⌋)
    (hclosed : ∀ j < m, ∀ p ∈ S (j+1), clockParent p ∈ S j)
    {j : ℕ} (hj : j ≤ m) {p : ClockNode (j+1)} (hp : p ∈ S j) :
    ⌊D (j+1) p / ρ ^ (2 / 3 : ℝ)⌋ = ⌊D' (j+1) p / ρ ^ (2 / 3 : ℝ)⌋ := by
  induction j with
  | zero =>
    have h := delta_eq_of_code_eq he hj hp
    unfold delta at h
    rw [hroot] at h
    exact sub_left_inj.mp h
  | succ j ih =>
    have h := delta_eq_of_code_eq he hj hp
    unfold delta at h
    rw [ih (Nat.le_of_succ_le hj) (hclosed j hj p hp)] at h
    exact sub_left_inj.mp h

/-- Sparse bound (8) for density records. The constant `C` can be any
upper bound for both 48 and the node-count coefficient. -/
theorem sparse_length (hρ : 1 ≤ ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (S : Selection) (m : ℕ)
    {C p : ℝ} (hC : 48 ≤ C) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hlo : (2 : ℝ)^m * p ≤ ∑ j ∈ range (m+1), ((S j).card : ℝ))
    (hhi : (∑ j ∈ range (m+1), ((S j).card : ℝ)) ≤ C * (2 : ℝ)^m * p * (1 + log (1 / p))) :
    ((PolicyCode.encodeSigned (record ρ D S m)).length : ℝ) ≤
      7 * C * (1 + log (1 + 2 * C)) * (2 : ℝ)^m * p * (1 + log (1 / p))^2 *
        (1 + log (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m)) := by
  have hρ' := zero_lt_one.trans_le hρ
  have hA := factor_ge_one hρ' hD hm m
  apply PolicyCode.sparse_length _ (by positivity) (by linarith) hp hp₁ hA
  · rwa [record_length, Nat.cast_sum]
  · rwa [record_length, Nat.cast_sum]
  · refine (record_moment hρ' hD hm S m).trans ?_
    have h₁ := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (record ρ D S m).length)
      (by linarith : 1 ≤ C)
    have h₂ := mul_le_mul_of_nonneg_right hC (mul_nonneg
      (show 0 ≤ (2 : ℝ)^m by positivity)
      (Real.rpow_nonneg (zero_le_one.trans hA) (1 / 3 : ℝ)))
    linarith only [h₁, h₂]

/-- Full selection records every child through level `m + 1`. -/
def full : Selection := fun _ => univ

theorem full_count (m : ℕ) :
    (∑ j ∈ range (m+1), ((full j).card : ℝ)) = 4 * (2 : ℝ)^m - 2 := by
  have hc (j : ℕ) : ((full j).card : ℝ) = (2 : ℝ)^(j+1) := by
    unfold full ClockNode
    rw [card_univ, Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hc]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, pow_succ]
    ring

/-- Density part of the dense bound (9). The records themselves are
independent of the extra precision used when scanning the cuts. -/
theorem full_length (hρ : 1 ≤ ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (m : ℕ) :
    ((PolicyCode.encodeSigned (record ρ D full m)).length : ℝ) ≤
      7 * 48 * (1 + log (1 + 2 * 48)) * (2 : ℝ)^m *
        (1 + log (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m)) := by
  have hpow : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  have hlo : (2 : ℝ)^m * 1 ≤ ∑ j ∈ range (m+1), ((full j).card : ℝ) := by
    rw [full_count]
    linarith
  have hhi : (∑ j ∈ range (m+1), ((full j).card : ℝ)) ≤
      48 * (2 : ℝ)^m * 1 * (1 + log (1 / 1)) := by
    rw [full_count, div_one, log_one]
    linarith
  simpa only [div_one, log_one, add_zero, one_pow, mul_one] using
    sparse_length hρ hD hm full m le_rfl zero_lt_one le_rfl hlo hhi

end KiwiLean.P5a.DensityCode
