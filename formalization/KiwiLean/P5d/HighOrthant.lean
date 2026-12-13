import KiwiLean.P5d.GaussianBall
import KiwiLean.P5d.HighCut

/-! Sharp up to absolute constants, uniformly in dimension. The closed
upper orthant is deliberate: later it is used for weak comparisons. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal
noncomputable section

def standard (d : ℕ) : Measure (VectorD d) := Measure.pi (fun _ ↦ gaussianReal 0 1)

instance standard_prob (d : ℕ) : IsProbabilityMeasure (standard d) := by
  unfold standard
  infer_instance

variable {d : ℕ} {r : ℝ}

theorem scalar_lower (hr : 0 ≤ r) :
    1/2-r ≤ (gaussianReal 0 1).real (Set.Ioi r) := by
  let ν := gaussianReal 0 1
  have he : ν.real (Set.Iio (-r)) = ν.real (Set.Ioi r) := by
    have hs : Set.Iio (-r) = (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi r := by
      ext x
      simp only [Set.mem_Iio,Set.mem_preimage,Set.mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hs,← map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    simp only [ν,gaussianReal_map_neg,neg_zero]
  have hs : Set.univ ⊆ Set.Iio (-r) ∪ Set.Ioi r ∪ Set.Icc (-r) r := by
    intro x _
    simp only [Set.mem_union,Set.mem_Iio,Set.mem_Ioi,Set.mem_Icc]
    by_cases h : x < -r
    · exact Or.inl (Or.inl h)
    by_cases h' : r < x
    · exact Or.inl (Or.inr h')
    exact Or.inr ⟨le_of_not_gt h,le_of_not_gt h'⟩
  have ht := (measureReal_mono (μ := ν) hs (measure_ne_top ν _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [probReal_univ,he] at ht
  have h₁ : 1 ≤ √(2*π*((1:ℝ≥0):ℝ)) := by
    rw [NNReal.coe_one,mul_one]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [Real.pi_gt_three])
  have hb : ν.real (Set.Icc (-r) r) ≤ 2*r := by
    refine (scalar_ball one_pos hr).trans (mul_le_mul_of_nonneg_right ?_ hr)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h₁)
      (by norm_num : (0:ℝ) ≤ 2)
  change 1/2-r ≤ ν.real (Set.Ioi r)
  linarith only [ht,hb]

theorem scalar_upper (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Set.Ici (-r)) ≤ 1/2+r := by
  have he : Set.Ici (-r) = (fun x : ℝ ↦ -x) ⁻¹' (Set.Ioi r)ᶜ := by
    ext x
    simp only [Set.mem_Ici,Set.mem_preimage,Set.mem_compl_iff,Set.mem_Ioi,not_lt]
    constructor <;> intro h <;> linarith
  rw [he,← map_measureReal_apply (by fun_prop) measurableSet_Ioi.compl,gaussianReal_map_neg,
    neg_zero,probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith only [scalar_lower hr]

theorem standard_power (d : ℕ) (S : Set ℝ) :
    (standard d).real {x | ∀ c, x c ∈ S} = (gaussianReal 0 1).real S ^ d := by
  have he : {x : VectorD d | ∀ c, x c ∈ S} = Set.univ.pi (fun _ ↦ S) := by
    ext x
    simp [Set.mem_pi]
  rw [he,Measure.real,standard,Measure.pi_pi,prod_const,card_univ,
    Fintype.card_fin,ENNReal.toReal_pow]
  rfl

theorem standard_lower (hr : 0 ≤ r) (hd : 4*(d:ℝ)*r ≤ 1) :
    1/2 ≤ (2:ℝ)^d * (standard d).real {x | ∀ c, r < x c} := by
  let p := (gaussianReal 0 1).real (Set.Ioi r)
  have hp : 1-2*r ≤ 2*p := by unfold p; linarith only [scalar_lower hr]
  have ht (i : ℕ) : 1-i*(2*r) ≤ (2*p)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.cast_succ]
      have hnn : 0 ≤ p := measureReal_nonneg
      by_cases h : 0 ≤ 1-i*(2*r)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (show 0 ≤ 2*p by positivity))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hp h)
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg r)]
      · exact le_trans (by linarith only [hr,le_of_not_ge h] : 1-((i:ℝ)+1)*(2*r) ≤ 0)
          (mul_nonneg (pow_nonneg (show 0 ≤ 2*p by positivity) i) (by positivity))
  change 1/2 ≤ 2^d * (standard d).real {x | ∀ c, x c ∈ Set.Ioi r}
  rw [standard_power,← mul_pow]
  exact le_trans (by linarith only [hd] : 1/2 ≤ 1-d*(2*r)) (ht d)

theorem standard_upper (hr : 0 ≤ r) (hd : 4*(d:ℝ)*r ≤ 1) :
    (2:ℝ)^d * (standard d).real {x | ∀ c, -r ≤ x c} ≤ 3 := by
  change 2^d * (standard d).real {x | ∀ c, x c ∈ Set.Ici (-r)} ≤ 3
  rw [standard_power,← mul_pow]
  have hh : 2*(gaussianReal 0 1).real (Set.Ici (-r)) ≤ exp (2*r) :=
    le_trans (by linarith only [scalar_upper hr]) (Real.add_one_le_exp (2*r))
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) measureReal_nonneg) hh d).trans ?_
  rw [← Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr (by linarith only [hd] : d*(2*r) ≤ 1)).trans
    (by linarith only [Real.exp_one_lt_d9])

#print axioms standard_lower
#print axioms standard_upper
end
end KiwiLean.P5d.High
