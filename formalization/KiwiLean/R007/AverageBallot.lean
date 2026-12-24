import KiwiLean.R007.ForwardCuts

/-! # A square-root buffer pays for all cuts with probability Ω(n^(-1/4))

Average the cubic potential on the exact area fiber. The common sign
assignments are permutations of the full fiber, including its side.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT

def allowCount (n L : ℕ) : ℝ := Nat.card {u : atArea n // allowance L u.val}

private theorem path_count (n L : ℕ) :
    (∑ u : atArea n, (paths (weightedStep u) L:ℝ)) ≤ (2:ℝ)^n.sqrt * allowCount n L := by
  classical
  let f (u : atArea n) := if allowance L u.val then (1:ℝ) else 0
  have he : (∑ u : atArea n, f u) = allowCount n L := by
    rw [allowCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [f]
  calc
    _ ≤ ∑ u : atArea n, ∑ b : Fin n.sqrt → Bool, f (shuffle b u) := by
      apply sum_le_sum
      intro u _
      rw [paths,Nat.cast_sum]
      apply sum_le_sum
      intro b _
      change _ ≤ f (scramble b u)
      by_cases h : safe (weightedStep u) L b
      · simp [f,h,safe_allowance u b h]
      · simp [f,h]
        split <;> norm_num
    _ = _ := by
      rw [sum_comm]
      simp_rw [Equiv.sum_comp _ f,he]
      simp

theorem average_charge (n L : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    (L:ℝ) * (partCount n * (A^2 - (L:ℝ)^2) -
      3 * ∑ u : atArea n, energy (weightedStep u)) ≤ allowCount n L * A^3 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 ^ n.sqrt by positivity)
  have he := sum_le_sum (s:=univ) (fun u (_ : u ∈ univ) => cubic_ballot (weightedStep (n:=n) u) L ha)
  rw [← sum_mul] at he
  refine le_trans ?_ ((he.trans (mul_le_mul_of_nonneg_right (path_count n L)
    (pow_nonneg ha 3))).trans_eq (mul_assoc ..))
  rw [← mul_sum,← mul_sum]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,area_count_eq]
  exact le_of_eq (by ring)

def energyFactor (C : ℝ) := 8 * layerSum * C / continuumArea b

theorem energyFactor_nonneg {C : ℝ} (hc : 0 < C) : 0 ≤ energyFactor C :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) layerSum_nonneg) hc.le)
    continuum_area_at_center_pos.le

theorem energy_at_root {C : ℝ} (hc : 0 < C) {n : ℕ} (hn : 0 < n) (h : PriceAt n C) :
    (∑ u : atArea n, energy (weightedStep u)) ≤
      partCount n * energyFactor C * (n.sqrt:ℝ)^3 := by
  have hp := continuum_area_at_center_pos
  have hr : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ n by omega))
  have hb : n ≤ 4*n.sqrt^2 := by
    have := Nat.sqrt_lt'.mp (Nat.lt_succ_self n.sqrt)
    nlinarith
  have hm : temperature n ^ 2 ≤ 4*(n.sqrt:ℝ)^2 / continuumArea b := by
    rw [le_div_iff₀ hp,temperature_size n hn]
    exact_mod_cast hb
  refine (weighted_energy hc h).trans ?_
  have hP := partCount_pos n
  have hl := layerSum_nonneg
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (mul_pos hc hP).le) hl)
    (by norm_num)) (Nat.cast_nonneg _)).trans_eq (by unfold energyFactor; ring)

theorem buffered_count {C : ℝ} (hc : 0 < C) {n : ℕ} (hn : 0 < n) (h : PriceAt n C) :
    partCount n ≤ 2 * sqrt (2 + 6 * energyFactor C) * sqrt (n.sqrt:ℝ) *
      allowCount n n.sqrt := by
  let r := (n.sqrt:ℝ)
  let D := energyFactor C
  have hd : 0 ≤ D := energyFactor_nonneg hc
  have hr : 1 ≤ r := by
    have : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ n by omega))
    unfold r
    exact_mod_cast this
  have rp : 0 < r := zero_lt_one.trans_le hr
  let A := sqrt (2 + 6 * D) * sqrt r * r
  have hp : 0 < A := by unfold A; positivity
  have hs : A^2 = (2+6*D) * r^3 := by
    unfold A
    rw [mul_pow,mul_pow,Real.sq_sqrt rp.le,Real.sq_sqrt (by positivity)]
    ring
  have he : (∑ u : atArea n, energy (weightedStep u)) ≤ partCount n * D * r^3 :=
    energy_at_root hc hn h
  have hl : partCount n * (A^2/2) ≤ partCount n * (A^2 - r^2) -
      3 * (∑ u : atArea n, energy (weightedStep u)) := by
    rw [hs]
    nlinarith only [he,mul_nonneg (partCount_pos n).le (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r))]
  have e := (mul_le_mul_of_nonneg_left hl rp.le).trans (average_charge n n.sqrt hp.le)
  apply le_of_mul_le_mul_left _ (show 0 < r*(A^2/2) by positivity)
  unfold A at *
  change _ ≤ _ * (2 * sqrt (2 + 6 * D) * sqrt r * allowCount n n.sqrt)
  linear_combination e

#print axioms buffered_count
end KiwiLean.R007.Switch
