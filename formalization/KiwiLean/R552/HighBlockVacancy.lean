import KiwiLean.R552.BlockVacancyNormalization

/-! # Exact high-activity normalization on one reference block

The one-vacancy term has weight at least half the perfect term for
0 ≤ x ≤ 2d. Every nonperfect matching leaves at least two free
vertices, so the normalized mean vacancy count is at least 2/3.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

private theorem oneBlock_card (d : ℕ) : Fintype.card (BlockVertices 1 d) = 2*d := by
  simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,one_mul,two_mul]

private theorem oneBlock_vacancy_numerator (d : ℕ) (x : ℝ) :
    vacancyMean (blockGraph 1 d) x Finset.univ =
      (∑ t ∈ Finset.range (d+1), (x^t*(matchingCount (blockGraph 1 d) t:ℝ)) *
        (2*(d:ℝ)-2*(t:ℝ))) / matchValue (blockGraph 1 d) x := by
  let G := blockGraph 1 d
  have hn := oneBlock_card d
  have hL : matchLimit (BlockVertices 1 d) = d := by rw [matchLimit,hn]; omega
  unfold vacancyMean gibbsMean
  rw [hL]
  apply congrArg (· / matchValue G x)
  refine Finset.sum_congr rfl fun t _ => ?_
  have h (M : SizedMatching G t) :
      vacancyCount Finset.univ M.1 = 2*(d:ℝ)-2*(t:ℝ) := by
    have H := free_card_add M.2.1
    rw [M.2.2,hn] at H
    have H' : ((free M.1).card:ℝ)+2*(t:ℝ) = 2*(d:ℝ) := by exact_mod_cast H
    rw [vacancyCount_univ]
    linarith only [H']
  rw [Finset.sum_congr rfl (fun M _ => h M),Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,matchingCount_eq_card,mul_assoc]

theorem oneBlock_vacancyMean_ge {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (hxU : x ≤ 2*(d:ℝ)) :
    2/3 ≤ vacancyMean (blockGraph 1 d) x Finset.univ := by
  let G := blockGraph 1 d
  let w (t : ℕ) := x^t*(matchingCount G t:ℝ)
  let cols := ∑ t ∈ Finset.range d, w t
  let raw := ∑ t ∈ Finset.range (d+1), w t * (2*(d:ℝ)-2*(t:ℝ))
  have hw (t : ℕ) : 0 ≤ w t := by dsimp [w]; positivity
  have hL : matchLimit (BlockVertices 1 d) = d := by rw [matchLimit,oneBlock_card]; omega
  have hz : matchValue G x = cols+w d := by
    rw [matchValue_sum,hL,Finset.sum_range_succ]
  have htop : matchingCount G d = d.factorial := by
    simp [G]
  have hp : d-1+1 = d := Nat.sub_add_cancel hd
  have hTop' : matchingCount G (d-1) = d^2 * (d-1).factorial := by
    simp only [G,matchingCount_blockGraph,pow_one,coeff_blockPolynomial,Nat.choose_symm hd,Nat.choose_one_right]
  have hFactor : d.factorial = d*(d-1).factorial := by
    conv_lhs => rw [← hp,Nat.factorial_succ]
    rw [hp]
  have HW : w d ≤ 2*w (d-1) := by
    dsimp [w]
    rw [htop,hTop',hFactor,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    have hpow : x^d = x^(d-1)*x := (congrArg (fun n : ℕ => x^n) hp.symm).trans (pow_succ _ _)
    rw [hpow]
    calc
      _ = (x^(d-1)*((d:ℝ)*((d-1).factorial:ℝ)))*x := by ring
      _ ≤ (x^(d-1)*((d:ℝ)*((d-1).factorial:ℝ)))*(2*d) :=
        mul_le_mul_of_nonneg_left hxU (by positivity)
      _ = _ := by ring
  have hPart : w (d-1) ≤ cols :=
    Finset.single_le_sum (f := w) (fun t _ => hw t) (Finset.mem_range.mpr (by omega))
  have hCols : matchValue G x ≤ 3*cols := by
    linarith only [hz,HW,hPart]
  have hRaw : 2*cols ≤ raw := by
    unfold raw cols
    rw [Finset.sum_range_succ,sub_self,mul_zero,add_zero,Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' : (t:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ht)
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht']) (hw t)
  rw [oneBlock_vacancy_numerator]
  change 2/3 ≤ raw/matchValue G x
  apply (le_div_iff₀ (matchValue_pos G hx)).mpr
  linarith only [hCols,hRaw]

theorem reference_high_test_denominator_le {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : 0 ≤ x) (hxU : x ≤ 2*(d:ℝ))
    (h : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ r ≤ d, leftTest d h r-x*rightTest h r = c-r) :
    1+x*c ≤ 3*(d:ℝ) := by
  have H := reference_vacancy_normalization 1 d hx h he
  rw [oneBlock_card,Nat.cast_mul,Nat.cast_two] at H
  have H' := mul_le_mul_of_nonneg_left (oneBlock_vacancyMean_ge hd hx hxU)
    (show 0 ≤ 1+x*c by positivity)
  linarith only [H,H']

#print axioms reference_high_test_denominator_le

end KiwiLean.R552
