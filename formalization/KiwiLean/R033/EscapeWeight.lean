import KiwiLean.R033.EscapeGradePrice
import KiwiLean.R033.DyadConfiguredWeights
import KiwiLean.R033.ConfigurationRatio

/-! Multiply the Gaussian relaxation toll and the selected-row
posterior price before summing over the unbounded levels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem escape_split_product {ι : Type} [Fintype ι] (v M : ι → ℝ)
    (K C a r : ℝ) (c : ι → Option ℕ) :
    (∏ i ∈ selectedLevels c, K*(1+levelUpper v c i)^a) *
      (∏ i, gradePrice C r (v i) (M i) (c i)) =
    ∏ i, physicalSlotWeight K C a r (v i) (M i) (c i) := by
  rw [selectedLevels,Finset.prod_filter,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases e : c i <;> simp only [e,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,ite_true,ite_false,gradePrice,levelUpper,physicalSlotWeight,mul_one]

theorem escape_budget_nonneg {K C v M : ℝ} (kn : 0 ≤ K) (cn : 0 ≤ C) (vp : 0 < v) (mn : 0 ≤ M)
    (a r : ℝ) : 0 ≤ transferSlotBudget K C a r v M := by
  unfold transferSlotBudget
  positivity

theorem escape_weight_combine {ι Y : Type} [Fintype ι] [MeasurableSpace Y]
    (V : Measure Y) [IsFiniteMeasure V] {Z : ℝ} (zp : 0 < Z)
    {K C a r : ℝ} (kn : 0 ≤ K) (cn : 0 ≤ C) (an : 0 ≤ a)
    {s : ℝ} (powid : ∀ k : ℕ, ((2:ℝ)^k)^(a-2*r) = (s^2)^k)
    {v M : ι → ℝ} (vp : ∀ i, 0 < v i) (mn : ∀ i, 0 ≤ M i)
    {N : ℕ} (u : ι → Option (Fin N)) (A B : Set Y)
    (pay : V.real A ≤ (∏ i ∈ selectedLevels (uncap u), K*(1+levelUpper v (uncap u) i)^a)*Z)
    (post : V.real (A ∩ B) / V.real A ≤ ∏ i, gradePrice C r (v i) (M i) (uncap u i)) :
    V.real (A ∩ B) ≤ Z * ∏ i, levelWeight (transferSlotBudget K C a r (v i) (M i)) (s^2) (u i) := by
  have P := configuration_ratio V A B post pay
    (Finset.prod_nonneg (fun i _ => gradePrice_nonneg cn (mn i) ..))
    (Finset.prod_nonneg (fun i _ => mul_nonneg kn
      (rpow_nonneg (add_nonneg zero_le_one (level_upper_pos v vp _ i)) a))) zp.le
  rw [mul_comm _ Z,mul_assoc,escape_split_product] at P
  apply P.trans
  apply mul_le_mul_of_nonneg_left _ zp.le
  apply Finset.prod_le_prod₀ _ (fun i _ => physical_slot_weight_le kn cn an (vp i) (mn i)
    powid (u i))
  intro i _
  have := vp i
  have := mn i
  unfold physicalSlotWeight
  split <;> positivity

theorem escape_weight_sum {ι : Type} [Fintype ι] {K C a r B s : ℝ}
    (kn : 0 ≤ K) (cn : 0 ≤ C) (su : s < 1)
    {v M : ι → ℝ} (budget : (∑ i, (1+2*v i)^a * (M i/(v i)^2)^r) ≤ B) :
    (∑ i, transferSlotBudget K C a r (v i) (M i) / (1-s)) ≤ K*C*3^a*B / (1-s) := by
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr su.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ K*C*3^a))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by unfold transferSlotBudget; ring)

#print axioms escape_weight_combine
#print axioms escape_weight_sum
end KiwiLean.R033
