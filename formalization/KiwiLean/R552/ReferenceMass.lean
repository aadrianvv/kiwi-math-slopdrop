import KiwiLean.R552.BlockReversal

/-!
# Large block-count bounds uniform in the degree

For the fixed coefficient retain only allocations with at most
one vacancy in every block. For the evaluations the same truncation
and the exponential series give the requisite two-sided estimates.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Nat Topology
namespace KiwiLean.R552.Window
open Profile

variable {q d j : ℕ}

lemma scaled_one (hd : 0 < d) : scaled d 1 = 1 := by
  simp [scaled,hd.ne']

lemma mass_lower (hd : 0 < d) (q j : ℕ) :
    (q.choose j:ℝ) ≤ blockMass q d j := by
  let f (S : Finset (Fin q)) (i : Fin q) := if i ∈ S then (1:ℕ) else 0
  have hf : Function.Injective f := by
    intro S T he
    ext i
    have hh := congrFun he i
    by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp_all [f]
  have hs : (q.choose j:ℝ) = ∑ _S ∈ (univ : Finset (Fin q)).powersetCard j, (1:ℝ) := by
    simp [card_powersetCard]
  rw [hs,blockMass]
  refine sum_le_sum_of_injOn f hf.injOn ?_ ?_ ?_
  · refine image_subset_iff.mpr fun S h => ?_
    refine mem_piAntidiag.mpr ⟨?_,fun i _ => mem_univ i⟩
    simp only [f,sum_boole,filter_mem_eq_inter,univ_inter,(mem_powersetCard.mp h).2,Nat.cast_id]
  · intro S _
    have hh (i : Fin q) : scaled d (f S i) = 1 := by
      by_cases h : i ∈ S
      · simpa only [f,ite_eq_left h] using scaled_one hd
      · simp [f,h,scaled]
    simp [hh]
  · intro g _ _
    exact prod_nonneg fun i _ => scaled_nonneg _ _

theorem reference_lower_limit (j : ℕ) :
    Tendsto (fun q : ℕ => (j ! : ℝ) * ((q.choose j:ℝ) / (q:ℝ)^j)) atTop (𝓝 1) := by
  have he : ∀ᶠ q : ℕ in atTop, (q : ℝ)^j ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    positivity
  have h := (Asymptotics.isEquivalent_iff_tendsto_one he).mp (isEquivalent_descFactorial j)
  refine h.congr' (Eventually.of_forall fun q => ?_)
  simp only [Pi.div_apply,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_div_assoc]

lemma series_bounds (hd : 0 < d) (t : ℝ) :
    1+t^2 ≤ series d t ∧ series d t ≤ Real.exp (t^2) := by
  constructor
  · have hh : range 2 ⊆ range (d+1) := range_mono (by omega)
    have ht := sum_le_sum_of_subset_of_nonneg (f := fun i => scaled d i * t^(2*i)) hh
      (fun i _ _ => mul_nonneg (scaled_nonneg _ _) (Even.pow_nonneg (even_two.mul_right _) _))
    simpa only [sum_range_succ,sum_range_zero,zero_mul,mul_zero,pow_zero,zero_add,mul_one,
      scaled_one hd,one_mul,show scaled d 0 = 1 by simp [scaled],series] using ht
  · refine le_trans (sum_le_sum ?_) (Real.sum_le_exp_of_nonneg (sq_nonneg t) (d+1))
    intro i _
    have hi : scaled d i ≤ 1 / (i ! : ℝ) := by
      unfold scaled
      exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.choose_le_pow d i)) (by positivity)
    rw [pow_mul]
    exact (mul_le_mul_of_nonneg_right hi (pow_nonneg (sq_nonneg _) _)).trans_eq (by ring)

#print axioms mass_lower
#print axioms reference_lower_limit
#print axioms series_bounds
end KiwiLean.R552.Window
