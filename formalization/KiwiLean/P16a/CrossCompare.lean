module

public import KiwiLean.P16a.GlobalLower
public import KiwiLean.P16a.CrossBounds

/-! Compare the two crossover costs with a common polynomial target.
The shift by log log n accounts for the prime count in each reservoir. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Tilted
open scoped Nat.Prime

private lemma cross_sqrt_count :
    ∀ᶠ n : ℕ in atTop, (π n.sqrt:ℝ) ≤ 10*exp (log n/2 - log (log n)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_sqrt_atTop.comp hn).eventually
    (Chebyshev.eventually_primeCounting_le zero_lt_one),
    (tendsto_log_atTop.comp hn).eventually_gt_atTop 0, eventually_gt_atTop 0] with n hh hl hp
  change 0 < log n at hl
  change (π ⌊√(n:ℝ)⌋₊:ℝ) ≤ (log 4 + 1)*√(n:ℝ)/log √(n:ℝ) at hh
  rw [nat_floor_real_sqrt_eq_nat_sqrt,log_sqrt (Nat.cast_nonneg _)] at hh
  rw [exp_sub,exp_log hl,exp_half,exp_log (Nat.cast_pos.mpr hp)]
  refine hh.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hl]
  linarith only [mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (mul_nonneg (sqrt_nonneg (n:ℝ)) hl.le),mul_nonneg (sqrt_nonneg (n:ℝ)) hl.le]

/-- Arity three pays for the first reservoir. The chain exponent pays
for the second reservoir with its additional factor of π(√n)/t. -/
private lemma cross_exponent {L T D : ℝ} (hl : 0 < L)
    (he : D = T-L/3) (hd : 10^8 ≤ D) (hd' : D ≤ 0.18*L) :
    let E := L * B (min 1 (T/L))
    L/3-D ≤ E ∧ L/2-2.25*D ≤ E ∧ E ≤ L/2 := by
  intro E
  have hθ : 1/3 ≤ T/L := (le_div_iff₀ hl).mpr (by linarith)
  unfold E
  rw [min_eq_right ((div_le_iff₀ hl).mpr (by linarith))]
  have h₁ := mul_le_mul_of_nonneg_left
    ((term_le_D _ (by decide : 3 ≤ 3)).trans (D_le_B hθ)) hl.le
  have h₂ := mul_le_mul_of_nonneg_left (chain_le_B hθ) hl.le
  rw [term_three,mul_sub,mul_div_cancel₀ _ hl.ne'] at h₁
  rw [chain,← mul_div_assoc,mul_sub,mul_left_comm L (9:ℝ),mul_div_cancel₀ _ hl.ne'] at h₂
  exact ⟨by linarith only [h₁,he],by linarith only [h₂,he],
    by linarith only [mul_le_mul_of_nonneg_left (B_le_half (T/L)) hl.le]⟩

private lemma cross_cost {L J D t S E : ℝ} (hl : 0 < L) (hj : J = log L)
    (ht : 0 < t) (he : D = log t+J-L/3) (hd : 10^8 ≤ D) (hd' : D ≤ 0.18*L)
    (hp : S ≤ 10*exp (L/2-J)) (h₁ : L/3-D ≤ E) (h₂ : L/2-2.25*D ≤ E) :
    10^18*((reserve (L/3-D):ℝ)+(1+S/t)*reserve (L/3-1.25*D))*D ≤
      exp (E-J+log D+15000) := by
  have hm₀ := Cross.reserve_bound (d := L/3-D) hj hl (by linarith)
  have hm₁ := Cross.reserve_bound (d := L/3-1.25*D) hj hl (by linarith)
  have hm₀' := hm₀.trans (exp_le_exp.mpr (by linarith : L/3-D+10000-J+200 ≤ E-J+10200))
  have hm₁' := hm₁.trans (exp_le_exp.mpr (by linarith : L/3-1.25*D+10000-J+200 ≤ E-J+10200))
  have hs : S/t * reserve (L/3-1.25*D) ≤ 10 * exp (E-J+10200) := by
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right hp ht.le) hm₁
      (by positivity) (by positivity)) ?_
    rw [mul_div_assoc,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← exp_log ht,← exp_sub,← exp_add,exp_le_exp]
    linarith only [h₂,he]
  have hc : (10:ℝ)^18*12 ≤ exp 4800 := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by norm_num),log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  have hD : 0 < D := by linarith
  calc
    _ ≤ 10^18*(12*exp (E-J+10200))*D := by
      rw [add_mul (1:ℝ),one_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hm₀',hm₁',hs]) (by positivity)) hD.le
    _ ≤ exp 4800*exp (E-J+10200)*D := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (exp_pos _).le) hD.le
    _ = _ := by
      rw [← exp_add,← exp_log hD,← exp_add,log_exp]
      congr 1
      ring

/-- A common target exponent falls in the interval for uniform padding
and absorbs both costs of the crossover construction. -/
theorem cross_compare :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      let L := log n
      let J := log L
      let D := log t+J-L/3
      let M₀ := reserve (L/3-D)
      let M₁ := reserve (L/3-1.25*D)
      10^8 ≤ D → D ≤ 0.18*L →
      ∃ b : ℝ, 0.14 ≤ b ∧ b ≤ 3/5 ∧
        10^18*((M₀:ℝ)+(1+(π n.sqrt:ℝ)/t)*M₁)*D ≤ (n:ℝ)^b ∧
        (n:ℝ)^b ≤ exp 20000 * globalScale n t * D := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [cross_sqrt_count,hL.eventually_ge_atTop (10^6),eventually_gt_atTop 0,
    hL.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/100))]
      with n hp hl hn hj t ht
  intro L J D M₀ M₁ hd hd'
  change 10^6 ≤ L at hl
  have hl' : 0 < L := by linarith
  change ‖log L‖ ≤ 1/100*‖L‖ at hj
  rw [norm_of_nonneg (log_nonneg (by linarith : 1 ≤ L)),norm_of_nonneg hl'.le] at hj
  let E := shiftedExponent n t
  have hD : 0 < D := by linarith
  have hJ : log D ≤ J := log_le_log hD (by linarith)
  have he : L/3-D ≤ E ∧ L/2-2.25*D ≤ E ∧ E ≤ L/2 :=
    cross_exponent (T := log t+J) hl' rfl hd hd'
  let b := (E-J+log D+15000)/L
  have heq : (n:ℝ)^b = exp (E-J+log D+15000) := by
    rw [rpow_def_of_pos (Nat.cast_pos.mpr hn)]
    exact congrArg exp (mul_div_cancel₀ _ hl'.ne')
  refine ⟨b,(le_div_iff₀ hl').mpr ?_,(div_le_iff₀ hl').mpr ?_,?_,?_⟩
  · have hJ' : J ≤ 1/100*L := hj
    linarith only [hl',hJ',hd',he.1,log_nonneg (by linarith : 1 ≤ D)]
  · linarith only [hJ,he.2.2,hl]
  · rw [heq]
    exact cross_cost hl' rfl (Nat.cast_pos.mpr ht) rfl hd hd' hp he.1 he.2.1
  · have hpos : 0 ≤ E := mul_nonneg hl'.le (B_nonneg _)
    have hbound : exp (E-J) ≤ globalScale n t := by
      rw [exp_sub,show exp J = L from exp_log hl']
      exact le_trans (div_le_div_of_nonneg_left (exp_pos _).le
        (by positivity : 0 < 1+E) (by linarith only [he.2.2,hl])) (le_max_right _ _)
    rw [heq,exp_add,exp_add,exp_log hD]
    rw [mul_comm _ (exp 15000),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (exp_le_exp.mpr (by norm_num)) hbound (exp_pos _).le (exp_pos _).le) hD.le

end KiwiLean.P16a
