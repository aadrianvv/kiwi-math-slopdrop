module

public import KiwiLean.P16a.CrossProfile
public import KiwiLean.P16a.TiltedColor
public import KiwiLean.P16a.TiltedCoverBasic

/-! Endpoint and color estimates in the crossover regime. -/
@[expose] public section
namespace KiwiLean.P16a.Cross
open Real

private lemma exp_large : (10:ℝ)^14 ≤ exp 200 := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- Both endpoint logs and the reservoir cutoff are at least L/10.
Thus their prime-count denominators supply the full logarithmic saving. -/
private lemma scaled {L J x A C : ℝ} (hJ : J = log L) (hl : 0 < L)
    (hx : L ≤ 10*x) (hc : C ≤ 10^12) :
    C * exp A / x ≤ exp (A-J+200) := by
  have hx' : 0 < x := by linarith
  rw [exp_add,exp_sub,hJ,exp_log hl,div_mul_eq_mul_div,div_le_div_iff₀ hx' hl]
  have h : C*L ≤ exp 200*x := by
    linarith only [mul_le_mul_of_nonneg_right hc hl.le,hx,
      mul_le_mul_of_nonneg_right exp_large hx'.le,hx']
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos A).le]

lemma reserve_bound {L J d : ℝ} (hJ : J = log L) (hl : 0 < L) (hd : L ≤ 10*d) :
    (Tilted.reserve d : ℝ) ≤ exp (d+10000-J+200) := by
  have hd' : 0 < d := by linarith
  have h₁ : 1 ≤ 10^10 * exp (d+10000) / d := by
    rw [le_div_iff₀ hd']
    linarith only [add_one_le_exp (d+10000), hd']
  unfold Tilted.reserve
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans
    ((show 10^10 * exp (d+10000) / d + 1 ≤ (2*10^10) * exp (d+10000) / d by
      rw [mul_assoc (2:ℝ), mul_div_assoc (2:ℝ)]
      linarith only [h₁]).trans (scaled hJ hl hd (by norm_num)))

private lemma ratio {X K Y Z : ℝ} {k m : ℕ} (hk : 0 < k)
    (hm : exp Y/10^7 * exp Z ≤ 2*(m:ℝ)) (hk' : (k:ℝ) ≤ 10/exp (-K))
    (h : X+K+200 ≤ Y+Z) : exp X ≤ (m:ℝ)/k := by
  rw [exp_neg, div_inv_eq_mul] at hk'
  rw [le_div_iff₀ (by positivity)]
  have he : exp (X+K)*10^14 ≤ exp Y * exp Z := by
    refine le_trans (mul_le_mul_of_nonneg_left exp_large (exp_pos _).le) ?_
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.mpr h
  rw [exp_add] at he
  linarith only [he,hm,mul_le_mul_of_nonneg_left hk' (exp_pos X).le,
    mul_pos (exp_pos X) (exp_pos K)]

/-- The uniform estimate accounts for all first endpoints. The centered
estimate cancels the distance penalty in the cost and supplies enough
pairs to pay for both second endpoints and reservoirs. -/
theorem bounds {L J D d L' A B : ℝ} {r k m v w : ℕ}
    (hJ : J = log L) (hD : 10^8 ≤ D) (hDL : D ≤ 0.18*L)
    (hd : L/3-1.25*D ≤ d) (_hd' : d ≤ L/3-D) (hr : r ≤ 20)
    (ha : B ≤ A) (hb : d+10000 ≤ B) (hA : A ≤ L/3+0.8*D+1)
    (hk : 0 < k) (hv : 0 < v) (ha' : (v:ℝ) ≤ 10*exp A/A) (hw : (w:ℝ) ≤ 10*exp B/B)
    (hk' : (k:ℝ) ≤ 10/exp (-cost L D L' A B r))
    (hm : exp (L/3+D-J)/10^7 *
      exp (-(r:ℝ)-(|A-ref L L' r/r|+|B-ref L L' r/r|)/200-40) ≤ 2*(m:ℝ))
    (hm' : exp (L/3+D-J)/10^7 * exp (-D/10) ≤ 2*(m:ℝ)) :
    4*v ≤ m ∧ 10000*((w:ℝ)+(↑(2*Tilted.reserve d:ℕ):ℝ)) ≤ colorBound m v k := by
  have hl : 0 < L := by linarith only [hD,hDL]
  have hd₀ : L ≤ 10*d := by linarith only [hd,hDL,hl]
  have hv' : (v:ℝ) ≤ exp (A-J+200) :=
    ha'.trans (scaled hJ hl (by linarith only [hd₀,hb,ha]) (by norm_num))
  constructor
  · have he : 10^14 * exp (A-J+200) ≤ exp (L/3+D-J) * exp (-D/10) := by
      refine le_trans (mul_le_mul_of_nonneg_right exp_large (exp_pos _).le) ?_
      rw [← exp_add, ← exp_add]
      exact exp_le_exp.mpr (by linarith only [hD,hA])
    exact_mod_cast (show 4*(v:ℝ) ≤ m by
      linarith only [he,hm',hv',Nat.cast_nonneg (α := ℝ) v])
  have hx : exp ((A+B)/2-J+1000) ≤ (m:ℝ)/k := by
    apply ratio hk hm hk'
    unfold cost
    linarith only [show (r:ℝ) ≤ 20 by exact_mod_cast hr]
  have hc : exp (B-J+500-100) ≤ colorBound m v k :=
    Tilted.color_bound hk hv hx hv' (by linarith only [ha]) (by linarith only)
  have hw' : (w:ℝ) ≤ exp (B-J+200) :=
    hw.trans (scaled hJ hl (by linarith only [hd₀,hb]) (by norm_num))
  have hs : (Tilted.reserve d:ℝ) ≤ exp (B-J+200) :=
    (reserve_bound hJ hl hd₀).trans (exp_le_exp.mpr (by linarith only [hb]))
  push_cast
  refine le_trans ?_ hc
  calc
    _ ≤ 30000 * exp (B-J+200) := by linarith only [hw',hs]
    _ ≤ exp 200 * exp (B-J+200) :=
      mul_le_mul_of_nonneg_right (by linarith only [exp_large]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end KiwiLean.P16a.Cross
