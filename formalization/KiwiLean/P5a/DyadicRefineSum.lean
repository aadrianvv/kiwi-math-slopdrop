module

public import KiwiLean.P5a.DyadicLadder
public import KiwiLean.P5a.SparseRadius

/-! # Summing the probability radii over the clipped ladder -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset

set_option maxHeartbeats 1000000

variable {i n m : ℕ} {D : ClockTree} {ρ A F C : ℝ}

noncomputable def refineCostConstant (C : ℝ) := 2*(1+6*packetConstant C)+1

theorem refineCostConstant_nonneg (hC : 0 ≤ C) : 0 ≤ refineCostConstant C := by
  have hh := packetConstant_pos hC
  unfold refineCostConstant
  positivity

private theorem refined_rate (hC : 0 ≤ C) (hρ : 1 ≤ ρ) (_hL : 0 ≤ log n)
    (hN : log n ≤ (2:ℝ)^m)
    (hA : 1 ≤ codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m) (j : ℕ) :
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    let R := ρ^(2/3:ℝ)
    let U := refineRate ρ C D n m (precision R (j+1))
    0 ≤ U ∧ U ≤ refineCostConstant C * (1+j+log A) := by
  intro A R U
  have hP := packetConstant_pos hC
  have hR : 1 ≤ R := one_le_rpow hρ (by norm_num)
  have hl : 0 ≤ log A := log_nonneg hA
  have hu := log_nonneg ((one_le_div (zero_lt_one.trans_le (precision_ge_one R (j+1)))).mpr
    (precision_upper hR (j+1)))
  change 0 ≤ (1+6*packetConstant C) * (1+log A+log (R/precision R (j+1))) + log n / (2:ℝ)^m ∧
    (1+6*packetConstant C) * (1+log A+log (R/precision R (j+1))) + log n / (2:ℝ)^m ≤ _
  refine ⟨by positivity,?_⟩
  have hh : 1+log A+log (R/precision R (j+1)) ≤ 2*(1+j+log A) := by
    linarith only [precision_log hR j,hl,Nat.cast_nonneg (α := ℝ) j]
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+6*packetConstant C)
  have h₂ := (div_le_one (by positivity : 0 < (2:ℝ)^m)).mpr hN
  unfold refineCostConstant
  linarith only [h₁,h₂,hl,Nat.cast_nonneg (α := ℝ) j]

private theorem refined_term {P U V Q : ℝ}
    (hF : 0 ≤ F) (hP : 0 ≤ P) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hu : U ≤ P * Q) :
    56 * (√(F * V * U) + 32*U) ≤
      56 * (√(F*P)+32*P) * (√(V*Q) + Q) := by
  have hh := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ F*V))
  rw [show F*V*(P*Q) = F*P*(V*Q) by ring,sqrt_mul (by positivity : 0 ≤ F*P)] at hh
  linarith only [hh,hu,mul_nonneg (sqrt_nonneg (F*P)) hQ,mul_nonneg hP (sqrt_nonneg (V*Q))]

noncomputable def refineSumConstant (F C : ℝ) :=
  56 * (√(F*refineCostConstant C)+32*refineCostConstant C) * 17

theorem refine_rate_sum (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hρ : ρ = (2:ℝ)^i) (hl : 1 ≤ log (2*ρ))
    (hL : 0 ≤ log n) (hN : log n ≤ (2:ℝ)^m)
    (hA : 1 ≤ codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m)
    (ha : log (codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m) ≤ 5*log (2*ρ))
    (he : 48 * √(√ρ * log (2*ρ)^4) * log (2*ρ)^2 ≤ ρ^(1/3:ℝ)) :
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    let K := ρ^(1/3:ℝ)
    let B := √ρ * log (2*ρ)^4
    let U := fun j => refineRate ρ C D n m (precision (ρ^(2/3:ℝ)) (j+1))
    (∑ j ∈ range i, 56 * (√(F * (B + K^2*(1/2:ℝ)^j + 1) * U j) + 32*U j)) ≤
      refineSumConstant F C * K * √A := by
  intro A K B U
  have hp := refineCostConstant_nonneg hC
  have hr : 1 ≤ ρ := by rw [hρ]; exact one_le_pow₀ (by norm_num)
  have hK : 0 ≤ K := rpow_nonneg (zero_le_one.trans hr) _
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : 0 ≤ log A := log_nonneg hA
  have ht := refinement_sum (A := A) (B := B) hA hB hK (refinement_small hρ hl hA ha he)
  let P := refineCostConstant C
  have hstep (j : ℕ) :
      56 * (√(F * (B + K^2*(1/2:ℝ)^j + 1) * U j) + 32*U j) ≤
        56 * (√(F*P)+32*P) * (√((B + K^2*(1/2:ℝ)^j + 1)*(1+j+log A)) + (1+j+log A)) :=
    refined_term hF hp (by positivity) (by positivity) (refined_rate hC hr hL hN hA j).2
  refine (sum_le_sum (s := range i) fun j _ => hstep j).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (by unfold P; positivity)).trans_eq ?_
  unfold refineSumConstant P
  ring

end KiwiLean.P5a.SparseReplay
