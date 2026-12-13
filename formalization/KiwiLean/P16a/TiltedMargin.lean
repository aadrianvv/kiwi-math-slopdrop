module

public import KiwiLean.P16a.TiltedMeanBasic

/-! Margins for tilted thinning, uniform over the cardinality of the support
and the two leading log sizes. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Real

/-- The extra penalty is active only far above the optimal cardinality.
In that case the gap covers it with half the gap to spare. -/
private theorem penalty_le {L d μ G : ℝ} {r : ℕ}
    (hd : 500000 ≤ d) (hr : 3 ≤ (r:ℝ)) (hμ : μ = L/r) (hμ₀ : 0 ≤ μ)
    (hG : μ + ((r:ℝ)-2)*d - 3*sqrt (L*d) ≤ G) (hg : 0 ≤ G) :
    ((r:ℝ)-2)*penalty L d r ≤ G/2 := by
  have hd₀ : 0 < d := by linarith
  have hr₀ : 0 < (r:ℝ) := by linarith
  unfold penalty
  split_ifs with h
  · linarith
  have hm : μ*(r:ℝ) = L := hμ ▸ div_mul_cancel₀ _ hr₀.ne'
  have hu : μ ≤ (r:ℝ)*d/1000 := hμ.trans_le (not_le.mp h).le
  have hroot : sqrt (L*d) ≤ (r:ℝ)*d/30 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← hm]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (r:ℝ)*d by positivity),
      sq_nonneg ((r:ℝ)*d)]
  have hlog : 4*log d ≤ d/20 := by
    have hl := log_le_sub_one_of_pos (show 0 < d/100 by positivity)
    rw [log_div hd₀.ne' (by norm_num)] at hl
    linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100),hd]
  linarith only [hμ₀,hG,hroot,hd₀,mul_le_mul_of_nonneg_right hr hd₀.le,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ (r:ℝ)-2 by linarith)]

/-- When the mean is large compared with r d, the excess over the optimum
controls the mean directly. -/
private theorem mean_le {L d μ G r : ℝ} (hd : 500000 ≤ d)
    (hr : 3 ≤ r) (hμ : μ*r = L) (hm : 0 ≤ μ)
    (hG : μ+(r-2)*d - 3*sqrt (L*d) ≤ G) (hg : 0 ≤ G) :
    μ/(100*d) ≤ r+G/2 := by
  have hd₀ : 0 < d := by linarith
  rcases le_total μ (100*r*d) with h|h
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h,mul_nonneg hg hd₀.le]
  have hroot : sqrt (L*d) ≤ μ/10 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← hμ]
    linarith only [mul_le_mul_of_nonneg_left h hm]
  have hsmall : μ/(100*d) ≤ μ/4 := by
    apply div_le_div_of_nonneg_left hm (by norm_num)
    linarith
  linarith only [hr,hm,hG,hroot,hsmall,mul_le_mul_of_nonneg_right hr hd₀.le,hd]

/-- At small cardinality the mean is much larger than J. If the second
endpoint is near d and near the mean, compare the optimum with r - 1. -/
private theorem small_card {L J d U B μ W G : ℝ} {r : ℕ}
    (hJ : 10^6 ≤ J) (hL : L = exp J) (hd : d ≤ L/6)
    (hopt : ∀ p : ℕ, 3 ≤ p → U-J ≤ L/p+((p:ℝ)-2)*d) (hr : 3 ≤ r)
    (hμ : μ*(r:ℝ) = L) (hG : G = μ+((r:ℝ)-2)*d-(U-J))
    (hB : μ-B ≤ W) (hr' : (r:ℝ) ≤ J) (hw : W ≤ 1000*J) (hb : B ≤ d+J+12000) :
    4*J ≤ G := by
  have hJ₀ : 0 < J := by linarith
  have he := pow_div_factorial_le_exp J hJ₀.le 3
  norm_num [Nat.factorial] at he
  have hm : 10000*J ≤ μ := by
    apply (mul_le_mul_iff_left₀ (show 0 < (r:ℝ) by exact_mod_cast (show 0 < r by omega))).mp
    rw [hμ,hL]
    linarith only [he,mul_le_mul_of_nonneg_left hr' hJ₀.le,
      mul_le_mul_of_nonneg_right hJ (sq_nonneg J),sq_nonneg J]
  have hdμ : μ/2 < d := by linarith only [hm,hB,hw,hb,hJ]
  have hr4 : 4 ≤ r := by
    by_contra! h
    rw [show r = 3 by omega] at hμ
    norm_num at hμ
    linarith only [hd,hμ,hdμ]
  have hr₄ : 4 ≤ (r:ℝ) := by exact_mod_cast hr4
  have hh := hopt (r-1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
  have hdiv : L / ((r:ℝ)-1) ≤ μ+μ/3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hμ,mul_le_mul_of_nonneg_left hr₄ (show 0 ≤ μ by linarith)]
  linarith only [hh,hdiv,hG,hdμ,hm,hJ]

/-- After paying for the tilt, enough remains to control both the endpoint
density and the absolute number of surviving labels. -/
theorem margin {L J d U A B : ℝ} {r : ℕ}
    (hJ : 10^6 ≤ J) (hL : L = exp J) (hd : J/2 ≤ d) (hd' : d ≤ L/6)
    (hu : U-J ≤ 3*sqrt (L*d))
    (hopt : ∀ p : ℕ, 3 ≤ p → U-J ≤ L/p+((p:ℝ)-2)*d) (hr : 3 ≤ r)
    (ha : B ≤ A) (hb : d+10000 ≤ B) :
    let μ := L/r
    let W := |A-μ|+|B-μ|
    let G := μ+((r:ℝ)-2)*d-(U-J)
    let P := penalty L d r
    let M := G+W/200+9900*((r:ℝ)-2)-((r:ℝ)-2)*P
    2000*(r:ℝ)+W/1000+B/(100*d) ≤ M ∧ d+12000 ≤ B-J+M := by
  intro μ W G P M
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hd₀ : 500000 ≤ d := by linarith
  have hd₁ : 0 < d := by linarith
  have hμ₀ : 0 ≤ μ := div_nonneg (by rw [hL]; positivity) hr₀.le
  have hμ : μ*(r:ℝ) = L := div_mul_cancel₀ _ hr₀.ne'
  have hg : 0 ≤ G := sub_nonneg.mpr (hopt r hr)
  have hG : μ+((r:ℝ)-2)*d-3*sqrt (L*d) ≤ G := sub_le_sub_left hu _
  have hp := penalty_le hd₀ hr' (show μ = L/r from rfl) hμ₀ hG hg
  have hm : G/2+W/200+3300*(r:ℝ) ≤ M := by
    unfold M P
    linarith only [hp,hr']
  have hw : 0 ≤ W := by unfold W; positivity
  constructor
  · have h₁ := mean_le hd₀ hr' hμ hμ₀ hG hg
    have h₂ : W/(100*d) ≤ W/1000 :=
      div_le_div_of_nonneg_left hw (by norm_num) (by linarith)
    have h₃ : B/(100*d) ≤ μ/(100*d)+W/(100*d) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold W
      linarith only [ha,le_abs_self (A-μ),abs_nonneg (B-μ)]
    linarith only [h₁,h₂,h₃,hm,hw,hr']
  by_contra! h
  have hrj : (r:ℝ) ≤ J := by linarith only [h,hm,hJ,hw,hg,hb]
  have hwj : W ≤ 1000*J := by linarith only [h,hm,hJ,hr',hg,hb]
  have hb' : B ≤ d+J+12000 := by linarith only [h,hm,hr',hw,hg]
  have hB : μ-B ≤ W := by
    unfold W
    linarith only [abs_nonneg (A-μ),neg_le_abs (B-μ)]
  have hgap := small_card hJ hL hd' hopt hr hμ (show G = _ from rfl) hB hrj hwj hb'
  linarith only [h,hm,hgap,hb,hJ,hr',hw]

end KiwiLean.P16a.Tilted
