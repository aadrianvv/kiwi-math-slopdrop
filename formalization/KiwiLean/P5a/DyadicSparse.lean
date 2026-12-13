module

public import KiwiLean.P5a.DyadicClasses
public import KiwiLean.P5a.DyadicRateSum
public import KiwiLean.P5a.SparseRadius

/-! # Summing the realized initial-resolution comparisons

This reduces the full level mean to a single group-variance estimate.
The group partition and the entropy and probability-budget terms are
all handled here, including empty groups. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset ClockGrid SparseGrid
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {m i n : ℕ} {C F : ℝ} {D : ClockTree}

noncomputable def initialVariance (D : ClockTree) (ρ F : ℝ) (m j : ℕ) :=
  F * (ρ^(2/3:ℝ) + (2:ℝ)^j * groupFraction D ρ m j * ρ^(2/3:ℝ))

theorem initialVariance_nonneg (D : ClockTree) {ρ F : ℝ} (hρ : 0 ≤ ρ) (hF : 0 ≤ F)
    (m j : ℕ) : 0 ≤ initialVariance D ρ F m j := by
  have hp := (group_fraction_bounds D ρ m j).1
  unfold initialVariance
  positivity

theorem initial_sum (hD : ∀ l p, 0 ≤ D l p) (hmean : ∀ l, (𝔼 p, D l p) ≤ (2:ℝ)^i)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hL : 1 ≤ log n) (hN : (log n)^12 ≤ (2:ℝ)^m)
    (hm : (m:ℝ) ≤ 2*log n) (hi : (i:ℝ) ≤ 2*log n) (hρ : (2:ℝ)^i ≤ (log n)^4)
    (f : ClockNode m → ℝ)
    (hcost : ∀ j : ℕ,
      let ρ := (2:ℝ)^i
      let S := group D ρ m j
      let R := sparseRate ρ C D n S
      S.Nonempty → |∑ p ∈ S, f p| / (2:ℝ)^m ≤
        56 * (√(initialVariance D ρ F m j * R) + 16*R)) :
    let ρ := (2:ℝ)^i
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    |𝔼 p, f p| ≤ sparseSumConstant groupConstant (5*F) (packetConstant C) *
      ρ^(1/3:ℝ) * √A := by
  intro ρ A
  let K := ρ^(1/3:ℝ)
  let L := log n
  let V := initialVariance D ρ F m
  let p := groupFraction D ρ m
  let T := group D ρ m
  let U := fun j => sparseRate ρ C D n (T j)
  have hr : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hr' := zero_lt_one.trans_le hr
  have hK : 1 ≤ K := one_le_rpow hr (by norm_num)
  have hR : K^2 = ρ^(2/3:ℝ) := by
    unfold K
    rw [← rpow_mul_natCast hr'.le]
    norm_num
  have hA : 1 ≤ A := DensityCode.factor_ge_one hr' hD hmean m
  have hV (j) : 0 ≤ V j := initialVariance_nonneg D hr'.le hF m j
  have hU (j) : 0 ≤ U j := by
    have hh := log_nonneg hA
    have hP := packetConstant_pos hC
    have hp := (group_fraction_bounds D ρ m j).1
    have hL' := zero_le_one.trans hL
    change 0 ≤ packetConstant C * groupFraction D ρ m j *
      (1+log (1/groupFraction D ρ m j))^2 * (1+log A) + log n / (2:ℝ)^m
    positivity
  have hc : ((m+i+3:ℕ):ℝ) ≤ 8*L := by
    push_cast
    unfold L
    linarith
  have hv (j) : V j ≤ 5*F * (K^2 + (2:ℝ)^j * p j * K^2) := by
    unfold V initialVariance p
    have hp := (group_fraction_bounds D ρ m j).1
    rw [hR]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hd (j) : V j ≤ 5*F * L^4 := by
    have h₁ : ρ^(2/3:ℝ) ≤ ρ := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hr (by norm_num : (2/3:ℝ) ≤ 1)
    have h₂ : (2:ℝ)^j * groupFraction D ρ m j * ρ^(2/3:ℝ) ≤ 4*ρ :=
      group_mass hr hD hmean m j
    have h₃ : ρ ≤ L^4 := hρ
    unfold V initialVariance
    linarith only [mul_le_mul_of_nonneg_left h₁ hF, mul_le_mul_of_nonneg_left h₂ hF,
      mul_le_mul_of_nonneg_left h₃ hF]
  rw [expect_eq_sum_div_card,card_univ,card_clockNode,Nat.cast_pow,Nat.cast_ofNat,
    abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m),group_all hD hmean f]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (2:ℝ)^m)).trans ?_
  rw [sum_div]
  refine le_trans (b := ∑ j ∈ range (m+i+3), 56 * (√(V j * U j) + 16*U j)) ?_ ?_
  · apply sum_le_sum
    intro j _
    rcases (T j).eq_empty_or_nonempty with h | h
    · change |∑ p ∈ T j, f p| / (2:ℝ)^m ≤ _
      rw [h,sum_empty,abs_zero,zero_div]
      have := hU j
      positivity
    · exact hcost j h
  · exact sparse_rate_sum (p := p) (V := V) (C := groupConstant) hA (by unfold groupConstant; positivity)
      (packetConstant_pos hC).le (by positivity : 0 ≤ 5*F) hK hL hN hc
      (fun j _ => (group_fraction_bounds D ρ m j).1)
      (fun j _ => (group_fraction_bounds D ρ m j).2) (fun j _ => group_size hr' hD hmean m j)
      (fun j _ => hV j) (fun j _ => hv j) (fun j _ => hd j)

end KiwiLean.P5a.SparseReplay
