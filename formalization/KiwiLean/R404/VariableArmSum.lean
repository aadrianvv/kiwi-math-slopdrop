import KiwiLean.R404.VariableArmPrice
import KiwiLean.R404.Dec23TwoWallGeometrySum

/-! Sum four-arm probabilities across one constant-bias square.
Near its wall, the homogeneous inner radius shrinks but the four
outer continuations still pay the one-arm exponent four times. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory Pivotal PeriodicPlateau ArmMenger ArmScaleCost
open scoped Classical

variable {p q : Bias} {R A : ℝ} {f : Site → Bias}

def variableArmCoeff (A : ℝ) : ℝ := A * (2*A)^4 * cornerBudget (5/6) 0 * 4

theorem variableArmCoeff_pos (A1 : 1 ≤ A) : 0 < variableArmCoeff A := by
  have ap := zero_lt_one.trans_le A1
  have a := dyadicCountConstant_pos (a:=5/6) (b:=1) (by norm_num)
  have b := dyadicCountConstant_pos (a:=0) (b:=1) (by norm_num)
  unfold variableArmCoeff cornerBudget
  positivity

private theorem variable_point (A1 : 1 ≤ A) (prices : TagPrices p R A) (inner : TagPrices q R A)
    (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) {k : ℕ} (kp : 1 ≤ k) (kr : (k:ℝ) ≤ R) (same : ∀ x ∈ boxAround z k, f x = q)
    (i : Site) (hi : i ∈ boxAround z k) :
    (variableLaw f).real {ω | FourBox ω i k} ≤
      A*(2*A)^4*(2:ℝ)^(5/6:ℝ)*(k:ℝ)^(-(5/12:ℝ)) * (axialWallDepth z i k)^(-(5/6:ℝ)) := by
  let s := max 1 (k - latticeDist z i)
  have sp : 1 ≤ s := le_max_left _ _
  have sk : s ≤ k := by unfold s; omega
  have sr : 0 < (s:ℝ) := Nat.cast_pos.mpr sp
  have ap := zero_lt_one.trans_le A1
  have point : (variableLaw f).real {ω | FourBox ω i k} ≤
      A*(s:ℝ)^(-(5/4:ℝ)) * ((2*A)^4 * ((s:ℝ)/k)^(5/12:ℝ)) := by
    by_cases small : s = 1
    · apply (variable_four_le A1 prices bound i sp sk kr).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [small,Nat.cast_one,Real.one_rpow,mul_one]
      exact measureReal_le_one.trans A1
    apply variable_four_price A1 prices bound i sp sk kr inner
    intro x hx
    apply same
    have d : latticeDist i x ≤ s := hx
    apply (latticeDist_triangle z i x).trans
    unfold s at *
    omega
  have d : latticeDist z i ≤ k := hi
  have depth : axialWallDepth z i k ≤ 2*s := by
    unfold axialWallDepth
    exact_mod_cast (show 1+((latticeDist z i:ℤ)-(k:ℤ)).natAbs ≤ 2*s by unfold s; omega)
  have pos : 0 < axialWallDepth z i k := by unfold axialWallDepth; positivity
  have shell : (s:ℝ)^(-(5/6:ℝ)) ≤ (2:ℝ)^(5/6:ℝ)*(axialWallDepth z i k)^(-(5/6:ℝ)) := by
    apply (Real.rpow_le_rpow_of_nonpos (half_pos pos) (show axialWallDepth z i k/2 ≤ (s:ℝ) by
      linarith only [depth]) (show -(5/6:ℝ) ≤ 0 by norm_num)).trans_eq
    rw [Real.div_rpow pos.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  apply point.trans
  rw [Real.div_rpow sr.le (by positivity),div_eq_mul_inv _ ((k:ℝ)^(5/12:ℝ)),←Real.rpow_neg (Nat.cast_nonneg k)]
  calc
    _ = A*(2*A)^4*(k:ℝ)^(-(5/12:ℝ)) * ((s:ℝ)^(-(5/4:ℝ)) * (s:ℝ)^(5/12:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add sr,show -(5/4:ℝ) + 5/12 = -(5/6) by norm_num]
      exact (mul_le_mul_of_nonneg_left shell (by positivity)).trans_eq (by ring)

theorem variable_four_sum_subset (A1 : 1 ≤ A) (prices : TagPrices p R A) (inner : TagPrices q R A)
    (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) {k : ℕ} (kp : 1 ≤ k) (kr : (k:ℝ) ≤ R) (same : ∀ x ∈ boxAround z k, f x = q)
    (U : Finset Site) (sub : ∀ i ∈ U, i ∈ boxAround z k) :
    (∑ i ∈ U, (variableLaw f).real {ω | FourBox ω i k}) ≤ variableArmCoeff A * (k:ℝ)^(3/4:ℝ) := by
  let C := A*(2*A)^4*(2:ℝ)^(5/6:ℝ)*(k:ℝ)^(-(5/12:ℝ))
  have ap := zero_lt_one.trans_le A1
  have cp : 0 ≤ C := by unfold C; positivity
  have kp' : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have pos := zero_lt_one.trans_le kp'
  have cb : 0 < cornerBudget (5/6) 0 := by
    have a := dyadicCountConstant_pos (a:=5/6) (b:=1) (by norm_num)
    have b := dyadicCountConstant_pos (a:=0) (b:=1) (by norm_num)
    unfold cornerBudget; positivity
  apply (true_two_wall_sum U z k (fun i hi =>
    (show latticeDist z i ≤ k from sub i hi).trans (by omega)) (a:=5/6) (b:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) cp
    (fun i => (variableLaw f).real {ω | FourBox ω i k}) ?_).trans
  · rw [show (2:ℝ)-5/6-0 = 7/6 by norm_num]
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ 1+(k:ℝ))
        (show 1+(k:ℝ) ≤ 2*k by linarith only [kp']) (by norm_num : 0 ≤ (7/6:ℝ)))
      (mul_nonneg cp cb.le)).trans_eq
    rw [Real.mul_rpow (by norm_num) pos.le]
    calc
      _ = A*(2*A)^4*cornerBudget (5/6) 0 *
          ((2:ℝ)^(5/6:ℝ)*2^(7/6:ℝ)) * ((k:ℝ)^(-(5/12:ℝ))*(k:ℝ)^(7/6:ℝ)) := by
        unfold C; ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add pos,
          show (5/6:ℝ)+7/6 = 2 by norm_num,show -(5/12:ℝ)+7/6 = 3/4 by norm_num]
        norm_num [variableArmCoeff]
  intro i hi
  rw [neg_zero,Real.rpow_zero,mul_one]
  exact variable_point A1 prices inner bound z kp kr same i (sub i hi)

theorem variable_four_sum (A1 : 1 ≤ A) (prices : TagPrices p R A) (inner : TagPrices q R A)
    (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) {k : ℕ} (kp : 1 ≤ k) (kr : (k:ℝ) ≤ R) (same : ∀ x ∈ boxAround z k, f x = q) :
    (∑ i ∈ (finite_boxAround z k).toFinset, (variableLaw f).real {ω | FourBox ω i k}) ≤
      variableArmCoeff A * (k:ℝ)^(3/4:ℝ) :=
  variable_four_sum_subset A1 prices inner bound z kp kr same _
    (fun _ hx => (Set.Finite.mem_toFinset _).mp hx)

#print axioms variable_four_sum
end KiwiLean.R404.Triangular.GPSMarks
