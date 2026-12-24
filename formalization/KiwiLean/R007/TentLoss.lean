import KiwiLean.R007.TentFunction
import KiwiLean.R007.TiltedSpread

/-! # The loss in a single four-cut contrast, uniform over the target -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

def threshold (J : ℕ) := 1/(6*(J:ℝ))
def loss (J : ℕ) (a : ℝ) := a * threshold J / 48
def credit (M : ℝ) (J : ℕ) (a : ℝ) (j : ℕ) (u : DurfeeCode) :=
  1-loss J a + 2*loss J a/(4:ℝ)^j * ∑ t : Fin (4^j), yes (narrow M J (center j t) u)

theorem loss_range {J : ℕ} (hj : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    0 < loss J a ∧ 48*loss J a ≤ 1 := by
  have ht : 0 < threshold J := by unfold threshold; positivity
  have hu : threshold J ≤ 1 := by
    unfold threshold
    rw [div_le_one (by positivity)]
    linarith [show (1:ℝ) ≤ J by exact_mod_cast hj]
  unfold loss
  exact ⟨by positivity,by nlinarith⟩

theorem credit_nonneg {J : ℕ} (hj : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (M : ℝ) (j : ℕ) (u : DurfeeCode) : 0 ≤ credit M J a j u := by
  obtain ⟨hp,hq⟩ := loss_range hj ha ha'
  exact add_nonneg (by linarith : 0 ≤ 1 - loss J a)
    (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => yes_nonneg _)))

private theorem small_ball {d : ℕ} (x : Fin d → ℝ) {L : ℝ} (hl : 0 < L)
    (he : 2*L^2 ≤ ∑ i, x i ^ 2) (y : ℝ) :
    (∑ b, yes (|bitSum x b - y| < L)) ≤ 23 / 24 * 2^d := by
  rcases le_total 0 y with hy|hy
  · apply le_trans _ (bit_pass x hl he)
    exact sum_le_sum (fun b _ => yes_mono (fun h => by linarith [(abs_lt.mp h).1]))
  have he' : 2*L^2 ≤ ∑ i, (-x i)^2 := by simpa using he
  apply le_trans _ (bit_pass (fun i => -x i) hl he')
  apply sum_le_sum
  intro b _
  have hx : bitSum (fun i => -x i) b = -bitSum x b := by
    rw [bitSum,bitSum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases h : b i <;> simp
  rw [hx]
  exact yes_mono (fun h => by linarith [(abs_lt.mp h).2])

private theorem pay_loss {d J : ℕ} (hj : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (x : Fin d → ℝ) (he : 2*(threshold J)^2 ≤ ∑ i, x i ^ 2) (y : ℝ) :
    (∑ b, exp (-a * |bitSum x b - y|)) ≤ 2^d * (1-loss J a) := by
  have hl : 0 < threshold J := by unfold threshold; positivity
  have hb := small_ball x hl he y
  obtain ⟨hp,hq⟩ := loss_range hj ha ha'
  have hu (z : ℝ) : exp (-a * |z|) ≤
      (1-24*loss J a) + 24*loss J a * yes (|z| < threshold J) := by
    by_cases hz : |z| < threshold J
    · rw [yes_true hz,mul_one,sub_add_cancel]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg z))
    rw [yes_false hz,mul_zero,add_zero,neg_mul,exp_neg]
    apply (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
    have hh : 48 * loss J a + 1 ≤ exp (a*|z|) := by
      unfold loss
      apply le_trans _ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hz) ha.le]
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1-24*loss J a by linarith),
      mul_le_mul_of_nonneg_left hq hp.le]
  apply (sum_le_sum (s:=univ) (fun b => fun _ => hu (bitSum x b-y))).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    show (Fintype.card (Fin d → Bool):ℝ) = 2^d by simp]
  linear_combination 24 * loss J a * hb

theorem one_peak {n J : ℕ} (hj : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (u : atArea n) (j : ℕ) (hd : 4^(j+1) ≤ u.val.d) (y : ℝ) :
    (∑ b, exp (-a * |linear u b (tentW j) - y|)) ≤
      2^n.sqrt * credit (temperature n) J a j u.val := by
  let M := temperature n
  let x (i : Fin n.sqrt) := tentW j i.val * signal M i.val u.val
  let S := ∑ t : Fin (4^j), yes (narrow M J (center j t) u.val)
  obtain ⟨hp,_⟩ := loss_range hj ha ha'
  by_cases he : 2*(threshold J)^2 ≤ ∑ i, x i^2
  · apply (pay_loss hj ha ha' x he y).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => yes_nonneg _))
  have hs : (4:ℝ)^j ≤ 2*S := by
    let f (t : Fin (4^j)) : Fin n.sqrt :=
      ⟨center j t,(center_bounds j t).2.trans_le (hd.trans (side_le_root u))⟩
    have hf : Function.Injective f := by
      intro i k h
      have hh : 2*4^j+i.val = 2*4^j+k.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hu (t : Fin (4^j)) : 1 ≤ yes (narrow M J (center j t) u.val) +
        9*(J:ℝ)^2*4^j*x (f t)^2 := by
      by_cases ht : narrow M J (center j t) u.val
      · rw [yes_true ht]
        exact le_add_of_nonneg_right (by positivity)
      rw [yes_false ht,zero_add]
      have h1 : 1 ≤ (J:ℝ)*|signal M (center j t) u.val| :=
        le_of_not_gt (fun h => ht ⟨(center_bounds j t).2.trans_le hd,h⟩)
      have hh := pow_le_pow_left₀ zero_le_one
        (one_le_mul_of_one_le_of_one_le (tent_center j t) h1) 2
      simp only [one_pow,mul_pow,sq_abs] at hh
      rw [show ((2:ℝ)^j)^2 = 4^j by rw [← pow_mul,mul_comm j,pow_mul]; norm_num] at hh
      dsimp only [x,f]
      linear_combination hh
    have hb := sum_le_sum (s:=univ) (fun t _ => hu t)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at hb
    push_cast at hb
    have hf' : (∑ t, x (f t)^2) ≤ ∑ i, x i^2 := by
      rw [← sum_image (f:=fun i => x i ^ 2) hf.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hv := mul_le_mul_of_nonneg_left (hf'.trans (le_of_not_ge he))
      (show 0 ≤ 9*(J:ℝ)^2*4^j by positivity)
    rw [show 9*(J:ℝ)^2*4^j*(2*threshold J^2) = 4^j/2 by unfold threshold; field_simp; ring] at hv
    unfold S
    linarith
  apply le_trans (b:=∑ _ : Bits n.sqrt, (1:ℝ))
  · exact sum_le_sum (fun _ _ => exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,
    show (Fintype.card (Bits n.sqrt):ℝ) = 2^n.sqrt by simp [Bits]]
  apply le_mul_of_one_le_right (by positivity)
  change 1 ≤ 1-loss J a + 2*loss J a / 4^j * S
  rw [div_mul_eq_mul_div]
  have hw : loss J a ≤ 2*loss J a * S / 4^j :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hs hp.le])
  linarith

#print axioms one_peak
end KiwiLean.R007.Switch.Pressure
