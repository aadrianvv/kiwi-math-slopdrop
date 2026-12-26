import KiwiLean.R406.ShiftOrigin
import KiwiLean.R406.ProductNorm
import KiwiLean.R406.FirstSector

/-! The translated negative-ray product gives a comparison barrier on the
full complementary sector. It needs no assumption about the initial sign,
the value at the origin or the type at the limiting order. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

variable {a : ℝ} {L : ℝ → ℝ} {g : ℂ → ℂ}

lemma Rates.div_constant {f : ℝ → ℂ} {c : ℂ} (h : Rates L f a)
    (big : Tendsto L atTop atTop) (cp : c ≠ 0) :
    Rates L (fun r => f r / c) a := by
  have K : Rates L (fun _ => c) 0 := by
    constructor
    · intro t tp
      exact (tendsto_exp_atTop.comp (big.const_mul_atTop tp)).eventually
        (eventually_ge_atTop ‖c‖)
    · intro t tn
      exact (tendsto_exp_atBot.comp (big.const_mul_atTop_of_neg tn)).eventually
        (ge_mem_nhds (norm_pos_iff.mpr cp))
  have E : Rates L (fun r => (f r / c) * c) a := by simpa [cp] using h
  exact ⟨by simpa only [sub_zero] using E.up.cancel K.down,
    by simpa only [sub_zero] using E.down.cancel K.up⟩

lemma ray_re (t r : ℝ) : (ray t r).re = -(r*cos t) := by
  simp [ray,rot,Complex.mul_re,Complex.exp_re]

lemma neg_ray_center (t r : ℝ) : -ray t r = ray (t-π) r := by
  have H := rot_add (t-π) π
  rw [sub_add_cancel,rot_pi,mul_neg_one] at H
  rw [ray,ray,H,mul_neg,neg_neg]

lemma translated_barrier (A : OpenGap a) (big : Tendsto L atTop atTop)
    (main : ScaledIndicator L a 1 g) (o : OrderAtMost g (sectorOrder a))
    (d : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ x : ℝ, 0 ≤ x ∧ z = x)
    (many : Set.Infinite {z | g z = 0}) :
    ∃ B, Barrier L (gap a) (π+a) B := by
  obtain ⟨E,p⟩ := shifted_product o A.order_pos A.order_lt d axis many
  let f (z : ℂ) := g (z-1)
  have P : PositiveProduct f E := p
  have fn : f 0 ≠ 0 := by
    intro h
    obtain ⟨x,hx,e⟩ := axis _ h
    have H := congrArg Complex.re e
    simp at H
    linarith
  let B (z : ℂ) := f (-z) / f 0
  have cp (t : ℝ) (ht : t ∈ Icc (gap a) (π+a)) : 0 < cos (t-π) := by
    apply cos_pos_of_mem_Ioo
    unfold gap at ht
    exact ⟨by linarith [ht.1,A.hi],by linarith [ht.2,A.hi]⟩
  have lower (t : ℝ) (ht : t ∈ Icc (gap a) (π+a)) :
      ∃ c : ℝ, 0 < c ∧ Lower L (fun r => B (ray t r)) c := by
    have b : |t-π| < gap a := by
      have j := A.lt_gap
      unfold gap at ht j ⊢
      exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have T : Rates L (fun r => g (ray (t-π) r)) (profile a (t-π)) := by
      simpa only [one_mul] using
        (Rates.mk (main.up _ (b.trans A.gap_lt).le) (main.down _ (b.trans A.gap_lt)))
    refine ⟨_,A.profile_pos b,fun u hu => ?_⟩
    filter_upwards [(T.div_constant big fn).down u hu,eventually_ge_atTop (1/cos (t-π))]
      with r hr br
    unfold B
    rw [neg_ray_center]
    have R : (ray (t-π) r).re ≤ -1 := by
      rw [ray_re]
      exact neg_le_neg ((div_le_iff₀ (cp t ht)).mp br)
    exact hr.trans (by simpa [f] using P.shift_left R)
  have ab : gap a ≤ π+a := by unfold gap; linarith [A.pos]
  refine ⟨B,⟨by unfold B f;fun_prop,?_,lower _ (left_mem_Icc.mpr ab),
    lower _ (right_mem_Icc.mpr ab),?_⟩⟩
  · intro t ht r hr
    unfold B
    rw [neg_ray_center]
    apply P.lower_left
    rw [ray_re]
    exact neg_nonpos.mpr (mul_nonneg hr (cp t ht).le)
  · intro t _ht
    have T : Rates L (fun r => g (ray 0 r)) 1 := by
      simpa only [one_mul,profile,mul_zero,cos_zero] using
        (Rates.mk (main.up 0 (by rw [abs_zero]; exact pi_pos.le))
          (main.down 0 (by rw [abs_zero]; exact pi_pos)))
    refine ⟨2*1,fun u hu => ?_⟩
    filter_upwards [(T.div_constant big fn).up.square u hu,eventually_ge_atTop 2] with r hr br
    rw [norm_pow] at hr
    have J := P.upper_disk (z := -ray t r) br
      (by rw [norm_neg,norm_ray (by linarith)])
    apply J.trans
    have e : f (1-(r:ℂ)) = g (ray 0 r) := by
      simp only [f,ray,rot_zero,mul_one]
      congr 1
      ring
    rwa [e]

#print axioms translated_barrier
end KiwiLean.R406
