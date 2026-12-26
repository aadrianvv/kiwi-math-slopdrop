import KiwiLean.R007.ExactWingTail
import KiwiLean.R007.CubicBallot

/-! # Mean quadratic step budget under the exact-size uniform law -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory Filter Real Finset SideCLT

private def layer (j : ℕ) := 2*((j:ℝ)^2+1)
def layerSum := ∑' j : ℕ, layer j * exp (-(j:ℝ))
private theorem layer_nonneg (j : ℕ) : 0 ≤ layer j := by unfold layer; positivity

private theorem layers_summable : Summable (fun j : ℕ => layer j * exp (-(j:ℝ))) := by
  have he : ‖exp (-1)‖ < 1 := by rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]; norm_num
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 2 he).add
    (summable_geometric_of_norm_lt_one he)).mul_left 2
  apply h.congr
  intro j
  rw [← exp_nat_mul]
  simp only [layer,mul_neg,mul_one]
  ring

theorem layerSum_nonneg : 0 ≤ layerSum :=
  tsum_nonneg fun j => mul_nonneg (layer_nonneg j) (exp_pos _).le

theorem weightX_sum {C : ℝ} (hc : 0 < C) {n : ℕ} (h : PriceAt n C) (i : ℕ) :
    (∑ u : atArea n, weightX i u.val ^ 2) ≤ layerSum * (C * partCount n * temperature n ^ 2) := by
  classical
  let M := temperature n
  let f (u : atArea n) := weightX i u.val
  let J := univ.image (fun u : atArea n => ⌊f u/M⌋₊)
  have mp : 0 < M := temperature_pos _
  have f0 (u) : 0 ≤ f u := by unfold f weightX; positivity
  let g (j : ℕ) (u : atArea n) := if (j:ℝ)*M ≤ f u then layer j * M^2 else 0
  have g0 (j u) : 0 ≤ g j u := by
    unfold g
    split <;> simp [mul_nonneg (layer_nonneg j) (sq_nonneg _)]
  have he (u : atArea n) : f u ^ 2 ≤ ∑ j ∈ J, g j u := by
    let j := ⌊f u/M⌋₊
    have hj : j ∈ J := mem_image_of_mem _ (mem_univ u)
    refine le_trans ?_ (single_le_sum (f:=fun k => g k u) (fun k _ => g0 k u) hj)
    have hl := (le_div_iff₀ mp).mp (Nat.floor_le (div_nonneg (f0 u) mp.le))
    have hu : f u < ((j:ℝ)+1)*M := (div_lt_iff₀ mp).mp (Nat.lt_floor_add_one _)
    unfold g
    rw [ite_eq_left hl]
    refine (pow_le_pow_left₀ (f0 u) hu.le 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by unfold layer; nlinarith [sq_nonneg ((j:ℝ)-1)]) (sq_nonneg M)
  apply (sum_le_sum fun u _ => he u).trans
  rw [sum_comm]
  have hq := partCount_pos n
  refine le_trans (b := ∑ j ∈ J, (layer j * exp (-(j:ℝ))) * (C * partCount n * M^2)) ?_ ?_
  · apply sum_le_sum
    intro j _
    have ht := weightX_tail hc h i j
    calc
      _ = (Nat.card {u : atArea n // (j:ℝ)*temperature n ≤ weightX i u.val}:ℝ) *
          (layer j * M^2) := by
            rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
            simp [g,f,M,← sum_filter]
      _ ≤ C * partCount n * exp (-(j:ℝ)) * (layer j * M^2) :=
        mul_le_mul_of_nonneg_right ht (mul_nonneg (layer_nonneg j) (sq_nonneg _))
      _ = _ := by ring
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (layers_summable.sum_le_tsum _ (fun j _ => mul_nonneg (layer_nonneg j) (exp_pos _).le))
      (by positivity)

def flip (u : DurfeeCode) : DurfeeCode := ⟨u.d,u.counts.swap⟩

def flipAt (n : ℕ) : atArea n ≃ atArea n where
  toFun u := ⟨flip u.val,by
    change u.val.d^2 + arrayMass u.val.counts.2 + arrayMass u.val.counts.1 = n
    rw [Nat.add_right_comm]
    exact u.property⟩
  invFun u := ⟨flip u.val,by
    change u.val.d^2 + arrayMass u.val.counts.2 + arrayMass u.val.counts.1 = n
    rw [Nat.add_right_comm]
    exact u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def weightedStep {n : ℕ} (u : atArea n) (i : Fin n.sqrt) : ℤ :=
  ((i.val:ℤ)+1)*((countX i.val (flip u.val):ℤ)-countX i.val u.val)

theorem weighted_energy {C : ℝ} (hc : 0 < C) {n : ℕ} (h : PriceAt n C) :
    (∑ u : atArea n, energy (weightedStep u)) ≤
      (n.sqrt:ℝ) * (2 * (layerSum * (C * partCount n * temperature n ^ 2))) := by
  unfold energy
  rw [sum_comm]
  have aux (i : Fin n.sqrt) :
      (∑ u : atArea n, (weightedStep u i:ℝ)^2) ≤
        2 * (layerSum * (C * partCount n * temperature n ^ 2)) := by
    let f (u : atArea n) := weightX i.val u.val
    have hf (u) : 0 ≤ f u := by unfold f weightX; positivity
    have he (u : atArea n) : (weightedStep u i:ℝ) = f (flipAt n u) - f u := by
      simp [weightedStep,weightX,f,flipAt,mul_sub]
      exact Or.inl rfl
    refine le_trans (b := ∑ u : atArea n, (f (flipAt n u)^2 + f u^2)) ?_ ?_
    · apply sum_le_sum
      intro u _
      rw [he]
      nlinarith only [mul_nonneg (hf (flipAt n u)) (hf u)]
    rw [sum_add_distrib,Equiv.sum_comp (flipAt n) (fun u => f u ^ 2),← two_mul]
    exact mul_le_mul_of_nonneg_left (weightX_sum hc h i.val) (by norm_num)
  apply (sum_le_sum (fun i _ => aux i)).trans
  simp

#print axioms weighted_energy
end KiwiLean.R007.Switch
