import KiwiLean.P5d.SmoothTail
import KiwiLean.P5d.SmoothPair

/-! A telescoping relative Lindeberg price for the smoothed sum of
an arbitrary number of independent letters. The bad-tail charge is
linear in the number of replacements, not multiplied at every scale. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

def Near (p b x y : ℝ) : Prop :=
  x ≤ (1+p)*(y+b) ∧ y ≤ (1+p)*(x+b)

theorem cascade_step {x y z p q u e t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : 0 ≤ e) (ht : 0 ≤ t) (h : (1+p)*(1+q) ≤ 1+u)
    (hz : x ≤ (1+p)*z+e ∧ z ≤ (1+p)*x+e) (hn : Near q t z y) :
    Near u (e+t) x y := by
  constructor
  · have hh := hz.1.trans (add_le_add
      (mul_le_mul_of_nonneg_left hn.1 (by positivity : 0 ≤ 1+p)) le_rfl)
    rw [← mul_assoc] at hh
    have hu : 1 ≤ 1+u := le_trans
      (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1+p) (by linarith : 1 ≤ 1+q)) h
    linarith only [hh,mul_le_mul_of_nonneg_right h (add_nonneg hy ht),
      mul_le_mul_of_nonneg_right hu he]
  · have hh := hn.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add hz.2 le_rfl) (by positivity : 0 ≤ 1+q))
    have hu : 1+q ≤ 1+u := (le_mul_of_one_le_left (by positivity : 0 ≤ 1+q)
      (by linarith : 1 ≤ 1+p)).trans h
    linarith only [hh,mul_le_mul_of_nonneg_right h hx,
      mul_le_mul_of_nonneg_right hu (add_nonneg he ht)]

def cost (K M : ℝ) := 2048*K^3*M

theorem cost_step {K M w : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ M) (hw : 1 ≤ w)
    (hc : cost K M ≤ w) :
    (1+128*(K/w)^3*M)*(1+cost K M / bump w) ≤ 1+cost K M/w := by
  have hw₀ := zero_lt_one.trans_le hw
  have hbw := bump_inc w
  have hb₀ := hw₀.trans hbw
  have hb₁ : bump w ≤ 2*w := by nlinarith only [hw,bump_sq w]
  have hb₂ : bump w+w ≤ 3*w := by linarith only [hb₁]
  have he : (bump w-w)*(bump w+w) = 1 := by linarith only [bump_sq w]
  have hh : (bump w-w)*(3*w) ≥ 1 := he.symm.trans_le
    (mul_le_mul_of_nonneg_left hb₂ (sub_nonneg.mpr hbw.le))
  have hx : 1+cost K M / bump w ≤ 2 := by
    have hx := (div_le_one hb₀).mpr (hc.trans hbw.le)
    linarith only [hx]
  have hy : 256*(K/w)^3*M ≤ cost K M / w - cost K M / bump w := by
    have hf : 2*w ≤ 8*(bump w-w)*w^2 := by
      linarith only [mul_le_mul_of_nonneg_right hh hw₀.le,hw]
    have hg : bump w ≤ 8*(bump w-w)*w^2 := by linarith only [hf,hb₁,hw]
    unfold cost
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ K^3*M)]
  linarith only [hy,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 128*(K/w)^3*M)]

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
  {μ ν G : ProbabilityMeasure (VectorD d)} {c M K w R B : ℝ} {f : VectorD d → ℝ}

theorem single_swap (ξ : ProbabilityMeasure (VectorD d)) (h : Test B f) (hS : S.PosDef) (h₁ : Budget μ c M)
    (h₂ : Budget ν c M) (hG : Budget (stepLaw S) c M) (hm : Moments μ S)
    (hn : Moments ν S) (hw : 1 ≤ w) (hR : 1 ≤ R) (hk : K = size S⁻¹*R)
    (hc : K/w ≤ c) (hs : (K/w)^2*M ≤ 1/2) (r : ℕ) :
    (∫ v, addStep μ (stepLaw S) w f (∑ j, v j) ∂packet ξ r) ≤
      (1+128*(K/w)^3*M) * (∫ v, addStep ν (stepLaw S) w f (∑ j, v j) ∂packet ξ r) +
        B * exp (-(c*R)) * M^2 := by
  have hw₀ := zero_lt_one.trans_le hw
  have hi := ((h.addStep μ (stepLaw S) w).total r).integrable (packet ξ r)
  have hj := ((h.addStep ν (stepLaw S) w).total r).integrable (packet ξ r)
  rw [← integral_const_mul]
  have hu (x : ℝ) : x = (∫ _ : Fin r → VectorD d, x ∂packet ξ r) := by simp
  rw [hu (B * exp (-(c*R)) * M^2),← integral_add (hj.const_mul _) (integrable_const _)]
  refine integral_mono hi ((hj.const_mul _).add (integrable_const _)) fun v ↦ ?_
  let y := ∑ j, v j
  let g (z : VectorD d) := f (y+w • z)
  have hg : Test B g := h.comp (by fun_prop)
  have he (ξ : ProbabilityMeasure (VectorD d)) :
      addStep ξ (stepLaw S) w f y = shiftMean ξ (stepLaw S) w⁻¹ g := by
    unfold addStep blur shiftMean g
    simp only [smul_add,smul_smul,mul_inv_cancel₀ hw₀.ne',one_smul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_congr_ae
      (Eventually.of_forall fun z ↦ congrArg f (by abel)))
  change addStep μ (stepLaw S) w f y ≤ _ * addStep ν (stepLaw S) w f y + _
  rw [he,he]
  refine shift_letter hg hS h₁ h₂ hG hm hn ?_ hR ?_ hc hs
  · rw [abs_of_pos (inv_pos.mpr hw₀)]
    exact inv_le_one_of_one_le₀ hw
  · rw [abs_of_pos (inv_pos.mpr hw₀),div_eq_mul_inv,hk]

theorem replace_once (h : Test B f) (hS : S.PosDef) (h₁ : Budget μ c M)
    (hG : Budget (stepLaw S) c M) (hm : Moments μ S)
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hk : K = size S⁻¹*R)
    (hc : K/w ≤ c) (hs : (K/w)^2*M ≤ 1/2) (r : ℕ) :
    let a := smoothSum μ (stepLaw S) (r+1) w f
    let b := smoothSum μ (stepLaw S) r (bump w) f
    let p := 128*(K/w)^3*M
    let e := B * exp (-(c*R)) * M^2
    a ≤ (1+p)*b+e ∧ b ≤ (1+p)*a+e := by
  have hj := gaussian_moments hS
  have hu := single_swap μ h hS h₁ hG hG hm hj hw hR hk hc hs r
  have hl := single_swap μ h hS hG h₁ hG hj hm hw hR hk hc hs r
  simp_rw [gaussian_advance S hw h] at hu hl
  dsimp only
  rw [smooth_succ _ _ _ _ h]
  exact ⟨hu,hl⟩

theorem smooth_compare (h : Test B f) (hS : S.PosDef) (h₁ : Budget μ c M)
    (hG : Budget (stepLaw S) c M) (hm : Moments μ S)
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hk : K = size S⁻¹*R)
    (hc : K/w ≤ c) (hs : (K/w)^2*M ≤ 1/2) (hp : cost K M ≤ w) (r : ℕ) :
    Near (cost K M / w) ((r:ℝ)*(B * exp (-(c*R)) * M^2))
      (smoothSum μ (stepLaw S) r w f) (smoothSum (stepLaw S) (stepLaw S) r w f) := by
  have hM : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hG.cost
  have hB := (h.nonneg 0).trans (h.le 0)
  have hK : 0 ≤ K := by
    rw [hk]
    exact mul_nonneg (zero_le_one.trans (size_one _)) (zero_le_one.trans hR)
  induction r generalizing w with
  | zero =>
    simp only [Near,smoothSum,Finset.univ_eq_empty,sum_empty,integral_const,probReal_univ,one_smul,
      Nat.cast_zero,zero_mul,add_zero]
    have hw₀ := zero_lt_one.trans_le hw
    have hq : 0 ≤ cost K M / w := by unfold cost; positivity
    have hu := le_mul_of_one_le_left ((h.blur (stepLaw S) w).nonneg 0)
      (le_add_of_nonneg_right hq : 1 ≤ 1 + cost K M / w)
    exact ⟨hu,hu⟩
  | succ r ih =>
    have hw₀ := zero_lt_one.trans_le hw
    have hl := bump_inc w
    have hg := div_le_div_of_nonneg_left hK hw₀ hl.le
    have hb := hw₀.trans hl
    have hy := ih (hw.trans hl.le) (hg.trans hc)
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2) hM).trans hs)
      (hp.trans hl.le)
    rw [gaussian_recurse _ hw h,Nat.cast_succ,add_mul,one_mul,add_comm
      ((r:ℝ)*(B * exp (-(c*R)) * M^2))]
    refine cascade_step (integral_nonneg fun _ ↦ (h.blur _ _).nonneg _)
      (integral_nonneg fun _ ↦ (h.blur _ _).nonneg _) (by positivity) ?_ (by positivity)
      (by positivity) (cost_step hK hM hw hp) (replace_once h hS h₁ hG hm hw hR hk hc hs r) hy
    unfold cost; positivity

#print axioms cost_step
#print axioms smooth_compare
end
end KiwiLean.P5d.Smooth