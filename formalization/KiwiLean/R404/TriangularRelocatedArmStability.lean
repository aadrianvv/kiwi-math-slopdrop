import KiwiLean.R404.TriangularLocatedMicroscopicArm

/-! R404 (4): transport a centered Euclidean microscopic-arm estimate
to boundedly rounded marked sites. For any fixed b, compare radii
b (1 ± θ) with θ of order b^(3/4), so only centered estimates at
fixed scales are needed. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

def CenteredMicroscopicArmBound {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (b₀ c A : ℝ) : Prop :=
  ∀ j b, 0 < b → b < 2*b₀ → ∀ᶠ R in atTop,
    |(b*R)^armExponent * euclideanArmProb ((f j).p R) (b*R)-c| ≤ A*b^(3/4 : ℝ)

private theorem abs_armExponent_rpow_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    |u^armExponent-1| ≤ |u-1| := by
  have ha₀ : 0 ≤ armExponent := by norm_num [armExponent]
  have ha₁ : armExponent ≤ 1 := by norm_num [armExponent]
  by_cases h : u ≤ 1
  · have h₁ := Real.self_le_rpow_of_le_one hu h ha₁
    have h₂ : u^armExponent ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hu h ha₀
    rw [abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₁]
  · have h' : 1 ≤ u := (lt_of_not_ge h).le
    have h₁ := Real.rpow_le_self_of_one_le h' ha₁
    have h₂ := Real.one_le_rpow h' ha₀
    rw [abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [h₁]

private theorem arm_shift_scale {R b w c A θ P : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1/4) (hθ₂ : θ ≤ b^(3/4 : ℝ)/4)
    (hc : 0 < c) (hA : 0 ≤ A) (hDiff : |w-b| ≤ b*θ)
    (hArm : |(w*R)^armExponent*P-c| ≤ A*w^(3/4 : ℝ)) :
    |(b*R)^armExponent*P-c| ≤ (4*A+c)*b^(3/4 : ℝ) := by
  have hθb : b*θ ≤ b/4 := by
    have H := mul_le_mul_of_nonneg_left hθ₁ hb.le
    linarith only [H]
  have hW : b/2 ≤ w := by linarith only [(abs_le.mp hDiff).1,hθb,hb]
  have hW' : w ≤ 2*b := by linarith only [(abs_le.mp hDiff).2,hθb,hb]
  have hw : 0 < w := (half_pos hb).trans_le hW
  let u := b/w
  have hu : 0 < u := div_pos hb hw
  have hD : |u-1| ≤ 2*θ := by
    have he : u-1 = (b-w)/w := by dsimp [u]; field_simp
    rw [he,abs_div,abs_of_pos hw,abs_sub_comm]
    refine (div_le_iff₀ hw).2 (hDiff.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hW hθ]
  have hU := (abs_armExponent_rpow_sub_one_le hu.le).trans hD
  have hU₀ : 0 ≤ u^armExponent := Real.rpow_nonneg hu.le _
  have hU₂ : u^armExponent ≤ 2 := by linarith only [(abs_le.mp hU).2,hθ₁]
  have hPowW : w^(3/4 : ℝ) ≤ 2*b^(3/4 : ℝ) := by
    calc
      _ ≤ (2*b)^(3/4 : ℝ) := Real.rpow_le_rpow hw.le hW' (by norm_num)
      _ = (2 : ℝ)^(3/4 : ℝ)*b^(3/4 : ℝ) := Real.mul_rpow (by norm_num) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
        (Real.rpow_nonneg hb.le _)
  have he : (b*R)^armExponent = u^armExponent*(w*R)^armExponent := by
    rw [← Real.mul_rpow hu.le (mul_nonneg hw.le hR.le)]
    congr 1
    dsimp [u]
    field_simp
  rw [he,show u^armExponent*(w*R)^armExponent*P-c =
    u^armExponent*((w*R)^armExponent*P-c)+c*(u^armExponent-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hU₀,abs_of_pos hc]
  have h₁ : u^armExponent * |(w*R)^armExponent*P-c| ≤ 2 * (A*(2*b^(3/4 : ℝ))) :=
    (mul_le_mul hU₂ hArm (abs_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowW hA) (by norm_num))
  have h₂ : c*|u^armExponent-1| ≤ c*b^(3/4 : ℝ) :=
    mul_le_mul_of_nonneg_left (hU.trans (by linarith only [hθ₂,Real.rpow_nonneg hb.le (3/4 : ℝ)])) hc.le
  linarith only [h₁,h₂]

theorem locatedMicroscopicArmBound_of_centered {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {b₀ c A : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (h : CenteredMicroscopicArmBound f b₀ c A) :
    LocatedMicroscopicArmBound f b₀ c ((4*A+c)/c) := by
  intro j b hb hb₀
  let θ := min (1/4 : ℝ) (b^(3/4 : ℝ)/4)
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hb _) (by norm_num))
  have hθ₁ : θ ≤ 1/4 := min_le_left _ _
  have hθ₂ : θ ≤ b^(3/4 : ℝ)/4 := min_le_right _ _
  let e := b*θ
  have he : 0 < e := mul_pos hb hθ
  have he' : e ≤ b/4 := by
    have hh := mul_le_mul_of_nonneg_left hθ₁ hb.le
    linarith only [hh]
  have hLow : 0 < b-e := by linarith only [hb,he']
  have hHigh : b+e < 2*b₀ := by linarith only [hb,hb₀,he']
  filter_upwards [eventually_gt_atTop (0 : ℝ),(f j).rounding_eventually he,
    h j (b-e) hLow (by linarith only [he,hHigh]),
    h j (b+e) (add_pos hb he) hHigh] with R hR hx hLo hHi i
  let p := (f j).p R
  let x := (f j).points R i
  let v := (siteLaw p).real (locatedPointArm R x (z i) b)
  have hS := locatedPointArm_prob_sandwich (b := b) hR p x (z i) (hx i)
  have h₁ := arm_shift_scale hR hb hθ.le hθ₁ hθ₂ hc hA (w := b+e)
    (show |(b+e)-b| ≤ b*θ by rw [show b+e-b=e by ring,abs_of_pos he]) hHi
  have h₂ := arm_shift_scale hR hb hθ.le hθ₁ hθ₂ hc hA (w := b-e)
    (show |(b-e)-b| ≤ b*θ by rw [show b-e-b=-e by ring,abs_neg,abs_of_pos he]) hLo
  have hNon : 0 ≤ (b*R)^armExponent := Real.rpow_nonneg (mul_nonneg hb.le hR.le) _
  have h' : |(b*R)^armExponent * v-c| ≤ (4*A+c)*b^(3/4 : ℝ) := by
    apply abs_le.mpr
    exact ⟨by linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left hS.1 hNon],
      by linarith only [(abs_le.mp h₂).2,mul_le_mul_of_nonneg_left hS.2 hNon]⟩
  change |(b*R)^armExponent * v/c-1| ≤ ((4*A+c)/c)*b^(3/4 : ℝ)
  rw [show (b*R)^armExponent * v/c-1 = ((b*R)^armExponent * v-c)/c by field_simp,
    abs_div,abs_of_pos hc]
  exact ((div_le_iff₀ hc).2 (by field_simp; linarith only [h']))

#print axioms locatedMicroscopicArmBound_of_centered

end KiwiLean.R404.Triangular
